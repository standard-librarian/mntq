use std::path::{Path, PathBuf};
use std::process::ExitCode;

use clap::{Parser, Subcommand, ValueEnum};
use razi_ir::{LoweredDirectiveKind, analyze_dawr, load_and_lower_file};
use razi_lean::{export_module_to_lean, verify_lean_project};
use razi_smt::{SmtEngine, SolverKind};
use razi_syntax::normalize_arabic;

#[derive(Debug, Clone, Copy, ValueEnum)]
enum SolverArg {
    Z3,
    Cvc5,
}

impl From<SolverArg> for SolverKind {
    fn from(v: SolverArg) -> Self {
        match v {
            SolverArg::Z3 => SolverKind::Z3,
            SolverArg::Cvc5 => SolverKind::Cvc5,
        }
    }
}

#[derive(Parser, Debug)]
#[command(
    name = "razi",
    version,
    about = "razi-lean — Pure-Rust Post-Classical Arabic Mantiq (.mntq) Compiler, Z3 Hashiya Engine & Lean 4 Verifier"
)]
struct Cli {
    /// SMT solver backend (default: z3)
    #[arg(long, global = true, value_enum, default_value = "z3")]
    solver: SolverArg,

    #[command(subcommand)]
    command: Commands,
}

#[derive(Subcommand, Debug)]
enum Commands {
    /// تحقيق: Run Dawr check, mandatory Consistency Gate, Z3 validity, Musadara audit, and all embedded Hashiya directives
    Check {
        /// Path to `.mntq` file
        file: PathBuf,
        /// Optional specific claim label to verify
        #[arg(long)]
        claim: Option<String>,
        /// Emit machine-readable JSON
        #[arg(long)]
        json: bool,
    },
    /// منع: Drop a premise and synthesize a finite Kripke countermodel (سند المنع) in classical Arabic
    Man {
        /// Path to `.mntq` file
        file: PathBuf,
        /// Arabic name of the premise to drop
        #[arg(long)]
        premise: String,
        /// Optional Arabic name of the target claim
        #[arg(long)]
        claim: Option<String>,
        #[arg(long)]
        json: bool,
    },
    /// نقض: Search for a finite Kripke countermodel satisfying all premises while falsifying the claim
    Naqd {
        /// Path to `.mntq` file
        file: PathBuf,
        #[arg(long)]
        claim: Option<String>,
        #[arg(long)]
        json: bool,
    },
    /// فحص الاتساق: Mandatory finite consistency check proving premises are non-vacuous and non-contradictory
    Itsaq {
        /// Path to `.mntq` file
        file: PathBuf,
        #[arg(long)]
        json: bool,
    },
    /// فحص المصادرة: Extract minimal unsat core, report unused premises, and flag begging-the-question (تحذير مصادرة)
    Musadara {
        /// Path to `.mntq` file
        file: PathBuf,
        #[arg(long)]
        claim: Option<String>,
        #[arg(long)]
        json: bool,
    },
    /// Transpile `.mntq` + verified Z3 consistency/countermodels into compiling Lean 4 + Premises Used table
    ExportLean {
        /// Path to `.mntq` file
        file: PathBuf,
        /// Lean 4 namespace (e.g., Razi.Texts.Sanusi.Hashiya)
        #[arg(long)]
        namespace: Option<String>,
        /// Output `.lean` path (prints to stdout if omitted)
        #[arg(long)]
        out: Option<PathBuf>,
        /// Optional Markdown path for the Premises Used audit table
        #[arg(long)]
        audit_md: Option<PathBuf>,
    },
    /// CI Gate: Verify all `texts/` benchmarks in Z3, export Lean 4 modules, run `lake build` + `#print axioms` audit (0 sorry, 0 custom axioms)
    VerifyAll {
        /// Project root containing `texts/` and `lean/`
        #[arg(long)]
        root: Option<PathBuf>,
    },
    /// Start the `tower-lsp` Language Server for `.mntq` files on stdio
    Lsp,
    /// Launch the embedded RTL Arabic / LTR English Scholar Workbench (`razi-studio`)
    Studio {
        /// Port to serve on
        #[arg(long, default_value_t = 7860)]
        port: u16,
        /// Workspace root containing `texts/`
        #[arg(long)]
        root: Option<PathBuf>,
    },
}

#[tokio::main]
async fn main() -> ExitCode {
    let cli = Cli::parse();
    let engine = SmtEngine::new(cli.solver.into());

    match cli.command {
        Commands::Check { file, claim, json } => cmd_check(&engine, &file, claim.as_deref(), json),
        Commands::Man {
            file,
            premise,
            claim,
            json,
        } => cmd_man(&engine, &file, &premise, claim.as_deref(), json),
        Commands::Naqd { file, claim, json } => cmd_naqd(&engine, &file, claim.as_deref(), json),
        Commands::Itsaq { file, json } => cmd_itsaq(&engine, &file, json),
        Commands::Musadara { file, claim, json } => {
            cmd_musadara(&engine, &file, claim.as_deref(), json)
        }
        Commands::ExportLean {
            file,
            namespace,
            out,
            audit_md,
        } => cmd_export_lean(
            &engine,
            &file,
            namespace.as_deref(),
            out.as_deref(),
            audit_md.as_deref(),
        ),
        Commands::VerifyAll { root } => cmd_verify_all(&engine, root),
        Commands::Lsp => {
            razi_lsp::run_lsp_stdio().await;
            ExitCode::SUCCESS
        }
        Commands::Studio { port, root } => {
            let root = root.unwrap_or_else(|| std::env::current_dir().unwrap_or_default());
            if let Err(e) = razi_studio::serve_studio(root, port).await {
                eprintln!("خطأ في تشغيل razi-studio: {e}");
                return ExitCode::FAILURE;
            }
            ExitCode::SUCCESS
        }
    }
}

fn cmd_check(engine: &SmtEngine, file: &Path, claim: Option<&str>, json: bool) -> ExitCode {
    let module = match load_and_lower_file(file) {
        Ok(m) => m,
        Err(e) => {
            eprintln!("{e}");
            return ExitCode::FAILURE;
        }
    };

    let dawr = analyze_dawr(&module);
    let consistency = match engine.check_consistency(&module, &[], &[]) {
        Ok(c) => c,
        Err(e) => {
            eprintln!("{e}");
            return ExitCode::FAILURE;
        }
    };

    let mut validity_reports = Vec::new();
    let target_claims: Vec<_> = match claim {
        Some(c) => {
            let canon = normalize_arabic(c);
            module
                .claims
                .iter()
                .filter(|cl| cl.canonical_label == canon)
                .collect()
        }
        None => module.claims.iter().collect(),
    };

    for cl in target_claims {
        match engine.verify_claim(&module, cl, &[], &[]) {
            Ok(vr) => validity_reports.push(vr),
            Err(e) => {
                eprintln!("{e}");
                return ExitCode::FAILURE;
            }
        }
    }

    let mut man_reports = Vec::new();
    let mut taqyid_reports = Vec::new();
    for d in &module.directives {
        match &d.kind {
            LoweredDirectiveKind::Man {
                premise_canonical,
                claim_canonical,
                ..
            } => {
                if let Ok(mr) =
                    engine.run_man(&module, premise_canonical, claim_canonical.as_deref())
                {
                    man_reports.push(mr);
                }
            }
            LoweredDirectiveKind::Taqyid {
                premise_canonical,
                qualification,
                claim_canonical,
                ..
            } => {
                if let Ok(tr) = engine.run_taqyid(
                    &module,
                    premise_canonical,
                    qualification,
                    claim_canonical.as_deref(),
                ) {
                    taqyid_reports.push(tr);
                }
            }
            _ => {}
        }
    }

    if json {
        let payload = serde_json::json!({
            "file": file.display().to_string(),
            "dawr": dawr,
            "consistency": consistency,
            "validity": validity_reports,
            "man": man_reports,
            "taqyid": taqyid_reports,
        });
        println!("{}", serde_json::to_string_pretty(&payload).unwrap());
    } else {
        println!("═══ تحقيق: {} ═══", file.display());
        if dawr.has_dawr {
            for c in &dawr.cycles {
                println!("⚠ {}", c.arabic_message);
            }
        } else {
            println!("✓ فحص الدور (Dawr DAG): سليم (0 حلقات دور).");
        }
        println!(
            "{} فحص الاتساق: {}",
            if consistency.consistent { "✓" } else { "✗" },
            consistency.arabic_summary
        );
        for vr in &validity_reports {
            println!(
                "{} {}",
                if vr.valid { "✓" } else { "✗" },
                vr.arabic_summary
            );
            if !vr.premises_used.is_empty() {
                println!("  • المقدمات المستعملة: {}", vr.premises_used.join("، "));
            }
            if !vr.premises_unused.is_empty() {
                println!("  • المقدمات غير المستعملة: {}", vr.premises_unused.join("، "));
            }
        }
        for mr in &man_reports {
            println!("• [سند المنع] {}", mr.arabic_summary);
        }
        for tr in &taqyid_reports {
            println!("• [تقييد الحاشية] {}", tr.arabic_summary);
        }
    }

    if dawr.has_dawr || !consistency.consistent {
        ExitCode::FAILURE
    } else {
        ExitCode::SUCCESS
    }
}

fn cmd_man(
    engine: &SmtEngine,
    file: &Path,
    premise: &str,
    claim: Option<&str>,
    json: bool,
) -> ExitCode {
    let module = match load_and_lower_file(file) {
        Ok(m) => m,
        Err(e) => {
            eprintln!("{e}");
            return ExitCode::FAILURE;
        }
    };
    let prem_canon = normalize_arabic(premise);
    let claim_canon = claim.map(normalize_arabic);
    match engine.run_man(&module, &prem_canon, claim_canon.as_deref()) {
        Ok(rep) => {
            if json {
                println!("{}", serde_json::to_string_pretty(&rep).unwrap());
            } else {
                println!("{}", rep.arabic_summary);
            }
            ExitCode::SUCCESS
        }
        Err(e) => {
            eprintln!("{e}");
            ExitCode::FAILURE
        }
    }
}

fn cmd_naqd(engine: &SmtEngine, file: &Path, claim: Option<&str>, json: bool) -> ExitCode {
    let module = match load_and_lower_file(file) {
        Ok(m) => m,
        Err(e) => {
            eprintln!("{e}");
            return ExitCode::FAILURE;
        }
    };
    let claim_canon = claim.map(normalize_arabic);
    match engine.run_naqd(&module, claim_canon.as_deref()) {
        Ok(rep) => {
            if json {
                println!("{}", serde_json::to_string_pretty(&rep).unwrap());
            } else {
                println!("{}", rep.arabic_summary);
            }
            ExitCode::SUCCESS
        }
        Err(e) => {
            eprintln!("{e}");
            ExitCode::FAILURE
        }
    }
}

fn cmd_itsaq(engine: &SmtEngine, file: &Path, json: bool) -> ExitCode {
    let module = match load_and_lower_file(file) {
        Ok(m) => m,
        Err(e) => {
            eprintln!("{e}");
            return ExitCode::FAILURE;
        }
    };
    match engine.check_consistency(&module, &[], &[]) {
        Ok(rep) => {
            if json {
                println!("{}", serde_json::to_string_pretty(&rep).unwrap());
            } else {
                println!("{}", rep.arabic_summary);
            }
            if rep.consistent {
                ExitCode::SUCCESS
            } else {
                ExitCode::FAILURE
            }
        }
        Err(e) => {
            eprintln!("{e}");
            ExitCode::FAILURE
        }
    }
}

fn cmd_musadara(engine: &SmtEngine, file: &Path, claim: Option<&str>, json: bool) -> ExitCode {
    let module = match load_and_lower_file(file) {
        Ok(m) => m,
        Err(e) => {
            eprintln!("{e}");
            return ExitCode::FAILURE;
        }
    };
    let target = match claim {
        Some(c) => module.find_claim(&normalize_arabic(c)),
        None => module.claims.last(),
    };
    let Some(cl) = target else {
        eprintln!("لم يُعثر على دعوى لفحص المصادرة في {}", file.display());
        return ExitCode::FAILURE;
    };
    match engine.verify_claim(&module, cl, &[], &[]) {
        Ok(rep) => {
            if json {
                println!("{}", serde_json::to_string_pretty(&rep).unwrap());
            } else {
                println!("═══ فحص المصادرة: {} ═══", cl.arabic_label);
                println!("• المقدمات المستعملة (النواة الدنيا): {}", rep.premises_used.join("، "));
                println!(
                    "• المقدمات غير المستعملة: {}",
                    if rep.premises_unused.is_empty() {
                        "لا يوجد".to_string()
                    } else {
                        rep.premises_unused.join("، ")
                    }
                );
                if let Some(mw) = &rep.musadara_warning {
                    println!("⚠ {}", mw.arabic_message);
                } else {
                    println!("✓ لا توجد مصادرة على المطلوب (تتضافر عدة مقدمات لإنتاج الدعوى).");
                }
            }
            ExitCode::SUCCESS
        }
        Err(e) => {
            eprintln!("{e}");
            ExitCode::FAILURE
        }
    }
}

fn cmd_export_lean(
    engine: &SmtEngine,
    file: &Path,
    namespace: Option<&str>,
    out: Option<&Path>,
    audit_md: Option<&Path>,
) -> ExitCode {
    let module = match load_and_lower_file(file) {
        Ok(m) => m,
        Err(e) => {
            eprintln!("{e}");
            return ExitCode::FAILURE;
        }
    };
    let ns = namespace
        .map(String::from)
        .unwrap_or_else(|| format!("Razi.Texts.{}", pascal_case(&module.name)));
    match export_module_to_lean(&module, &ns, engine) {
        Ok(bundle) => {
            if let Some(out_path) = out {
                if let Some(parent) = out_path.parent() {
                    let _ = std::fs::create_dir_all(parent);
                }
                if let Err(e) = std::fs::write(out_path, &bundle.lean_code) {
                    eprintln!("فشل حفظ ملف Lean 4: {e}");
                    return ExitCode::FAILURE;
                }
                println!("✓ تم التصدير إلى {}", out_path.display());
            } else {
                println!("{}", bundle.lean_code);
            }
            if let Some(md_path) = audit_md {
                if let Err(e) = std::fs::write(md_path, &bundle.premises_markdown) {
                    eprintln!("فشل حفظ جدول المقدمات: {e}");
                    return ExitCode::FAILURE;
                }
            }
            ExitCode::SUCCESS
        }
        Err(e) => {
            eprintln!("{e}");
            ExitCode::FAILURE
        }
    }
}

fn cmd_verify_all(engine: &SmtEngine, root: Option<PathBuf>) -> ExitCode {
    let root = root.unwrap_or_else(|| std::env::current_dir().unwrap_or_default());
    let texts_dir = root.join("texts");
    let lean_dir = root.join("lean");

    if !texts_dir.exists() {
        eprintln!("لم يُعثر على مجلد النصوص: {}", texts_dir.display());
        return ExitCode::FAILURE;
    }

    let mut mntq_files = Vec::new();
    collect_mntq_files(&texts_dir, &mut mntq_files);
    mntq_files.sort();

    if mntq_files.is_empty() {
        eprintln!("لا توجد ملفات .mntq داخل {}", texts_dir.display());
        return ExitCode::FAILURE;
    }

    println!("═══ razi verify-all — بوابة التحقق الشاملة ═══");
    let mut lean_imports = vec![
        "module".to_string(),
        String::new(),
        "public import Razi.Core".to_string(),
        "public import Razi.Tactic".to_string(),
    ];
    let mut audit_sections = Vec::new();
    let mut total_countermodels = 0usize;
    let mut total_taqyids = 0usize;
    let mut total_musadara_caught = 0usize;

    for mntq in &mntq_files {
        let rel = mntq.strip_prefix(&texts_dir).unwrap_or(mntq);
        let rel_display = rel.display().to_string();
        let module = match load_and_lower_file(mntq) {
            Ok(m) => m,
            Err(e) => {
                eprintln!("✗ فشل تحليل {rel_display}: {e}");
                return ExitCode::FAILURE;
            }
        };

        let dawr = analyze_dawr(&module);
        if dawr.has_dawr {
            eprintln!("✗ تم رصد دور (Dawr) في {rel_display}:");
            for c in &dawr.cycles {
                eprintln!("  {}", c.arabic_message);
            }
            return ExitCode::FAILURE;
        }

        // Compute deterministic Lean module path: `Razi.Texts.<Book>.<File>`
        let parts: Vec<String> = rel
            .with_extension("")
            .components()
            .map(|c| pascal_case(&c.as_os_str().to_string_lossy()))
            .collect();
        let lean_ns = format!("Razi.Texts.{}", parts.join("."));
        let lean_rel_path = PathBuf::from("Razi/Texts")
            .join(parts.join("/"))
            .with_extension("lean");
        let lean_full_path = lean_dir.join(&lean_rel_path);

        let bundle = match export_module_to_lean(&module, &lean_ns, engine) {
            Ok(b) => b,
            Err(e) => {
                eprintln!("✗ فشل التصدير إلى Lean 4 لـ {rel_display}: {e}");
                return ExitCode::FAILURE;
            }
        };

        if !bundle.consistency.consistent {
            eprintln!("✗ فشل فحص الاتساق الإلزامي لـ {rel_display}: {}", bundle.consistency.arabic_summary);
            return ExitCode::FAILURE;
        }

        if let Some(parent) = lean_full_path.parent() {
            let _ = std::fs::create_dir_all(parent);
        }
        if let Err(e) = std::fs::write(&lean_full_path, &bundle.lean_code) {
            eprintln!("✗ تعذّر كتابة {}: {e}", lean_full_path.display());
            return ExitCode::FAILURE;
        }

        for a in &bundle.theorem_audits {
            if a.musadara_warning.is_some() {
                total_musadara_caught += 1;
            }
        }
        total_countermodels += bundle.countermodel_count;
        total_taqyids += bundle.taqyid_count;

        println!(
            "✓ {:45} | اتساق: نعم | مبرهنات: {:2} | نماذج مضادة: {} | تقييد: {}",
            rel_display,
            bundle.theorem_names.len(),
            bundle.countermodel_count,
            bundle.taqyid_count
        );

        lean_imports.push(format!("public import {lean_ns}"));
        audit_sections.push(bundle.premises_markdown);
    }

    // Write root `lean/Razi.lean` importing Core + all generated benchmark modules
    let root_lean_path = lean_dir.join("Razi.lean");
    let root_lean_content = format!("{}\n", lean_imports.join("\n"));
    if let Err(e) = std::fs::write(&root_lean_path, root_lean_content) {
        eprintln!("✗ تعذّر تحديث lean/Razi.lean: {e}");
        return ExitCode::FAILURE;
    }

    // Write consolidated Premises Used Epistemic Audit report
    let audit_path = lean_dir.join("PREMISES_AUDIT.md");
    let audit_content = format!(
        "# سجل التدقيق المعرفي والمقدمات المستعملة (Premises Used Audit)\n\n{}\n",
        audit_sections.join("\n---\n\n")
    );
    let _ = std::fs::write(&audit_path, audit_content);

    // Run `cd lean && lake build` + `#print axioms` audit!
    println!("\n═══ بناء نواة Lean 4 وفحص #print axioms (`lake build`) ═══");
    match verify_lean_project(&lean_dir) {
        Ok(report) => {
            println!(
                "✓ نجاح `lake build` — صفر `sorry`، صفر custom `axiom`s! تم تدقيق {} مبرهنة في `#print axioms`.",
                report.axiom_audits.len()
            );
            println!(
                "✓ الملخص الشامل: {} نص كلامي | {} نموذج مضاد (سند منع/نقض) | {} تقييد | {} تحذير مصادرة مُكتشف.",
                mntq_files.len(),
                total_countermodels,
                total_taqyids,
                total_musadara_caught
            );
            println!("✓ جدول المقدمات المستعملة: {}", audit_path.display());
            ExitCode::SUCCESS
        }
        Err(e) => {
            eprintln!("✗ فشل تدقيق Lean 4: {e}");
            ExitCode::FAILURE
        }
    }
}

fn collect_mntq_files(dir: &Path, out: &mut Vec<PathBuf>) {
    if let Ok(entries) = std::fs::read_dir(dir) {
        for entry in entries.flatten() {
            let p = entry.path();
            if p.is_dir() {
                collect_mntq_files(&p, out);
            } else if p.extension().and_then(|s| s.to_str()) == Some("mntq") {
                out.push(p);
            }
        }
    }
}

fn pascal_case(input: &str) -> String {
    input
        .split(|c: char| !c.is_ascii_alphanumeric())
        .filter(|s| !s.is_empty())
        .map(|part| {
            let mut chars = part.chars();
            match chars.next() {
                Some(first) => first.to_ascii_uppercase().to_string() + chars.as_str(),
                None => String::new(),
            }
        })
        .collect::<Vec<_>>()
        .join("")
}
