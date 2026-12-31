use std::collections::HashSet;
use std::io::Write;
use std::process::{Command, Stdio};

use razi_ir::{KripkeModule, ModalFormula, NamedAssertion, NamedClaim};
use serde::{Deserialize, Serialize};
use thiserror::Error;

use crate::emitter::{
    build_model_value_queries, emit_bounded_header, emit_formula_smt, emit_unbounded_header,
};
use crate::model::{FiniteKripkeModel, SExpr, parse_sexprs};
use crate::narrator::{AlloyKripkeGraph, narrate_model_arabic};

#[derive(Debug, Clone, Copy, PartialEq, Eq, Default, Serialize, Deserialize)]
pub enum SolverKind {
    #[default]
    Z3,
    Cvc5,
}

impl SolverKind {
    pub fn binary_name(self) -> &'static str {
        match self {
            SolverKind::Z3 => "z3",
            SolverKind::Cvc5 => "cvc5",
        }
    }
}

#[derive(Debug, Error)]
pub enum SmtError {
    #[error("تعذّر تشغيل المحرك المنطقي '{solver}': {source}")]
    SpawnFailed {
        solver: String,
        #[source]
        source: std::io::Error,
    },
    #[error("فشل المحرك '{solver}' برمز خروج {code}: {stderr}")]
    SolverFailed {
        solver: String,
        code: i32,
        stderr: String,
    },
    #[error("لم يُعثر على الدعوى المطلوبة: {name}")]
    ClaimNotFound { name: String },
    #[error("لم يُعثر على المقدمة المطلوبة: {name}")]
    PremiseNotFound { name: String },
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ConsistencyReport {
    pub consistent: bool,
    pub model: Option<FiniteKripkeModel>,
    pub graph: Option<AlloyKripkeGraph>,
    pub arabic_summary: String,
    pub conflicting_premises: Vec<String>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ValidityReport {
    pub claim_arabic: String,
    pub valid: bool,
    pub solver_status: String,
    pub premises_used: Vec<String>,
    pub premises_unused: Vec<String>,
    pub musadara_warning: Option<MusadaraWarning>,
    pub countermodel: Option<FiniteKripkeModel>,
    pub countermodel_graph: Option<AlloyKripkeGraph>,
    pub arabic_summary: String,
    pub smt_script: String,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct MusadaraWarning {
    pub single_entailing_premises: Vec<String>,
    pub is_tautology: bool,
    pub arabic_message: String,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ManReport {
    pub dropped_premise_arabic: String,
    pub claim_arabic: String,
    pub premise_is_essential: bool,
    pub countermodel: Option<FiniteKripkeModel>,
    pub countermodel_graph: Option<AlloyKripkeGraph>,
    pub arabic_summary: String,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct TaqyidReport {
    pub premise_arabic: String,
    pub claim_arabic: String,
    pub consistency_after_repair: ConsistencyReport,
    pub validity_after_repair: ValidityReport,
    pub arabic_summary: String,
}

pub struct SmtEngine {
    pub solver: SolverKind,
    pub max_worlds: usize,
    pub max_entities: usize,
}

impl Default for SmtEngine {
    fn default() -> Self {
        Self {
            solver: SolverKind::Z3,
            max_worlds: 3,
            max_entities: 6,
        }
    }
}

impl SmtEngine {
    pub fn new(solver: SolverKind) -> Self {
        Self {
            solver,
            ..Default::default()
        }
    }

    fn run_smt2(&self, script: &str) -> Result<String, SmtError> {
        let bin = self.solver.binary_name();
        let mut cmd = Command::new(bin);
        match self.solver {
            SolverKind::Z3 => {
                cmd.args(["-in", "-smt2", "-t:3000"]);
            }
            SolverKind::Cvc5 => {
                cmd.args(["--lang", "smt2", "--finite-model-find", "--tlimit=5000"]);
            }
        }
        let mut child = cmd
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .map_err(|source| SmtError::SpawnFailed {
                solver: bin.to_string(),
                source,
            })?;

        if let Some(mut stdin) = child.stdin.take() {
            stdin
                .write_all(script.as_bytes())
                .map_err(|source| SmtError::SpawnFailed {
                    solver: bin.to_string(),
                    source,
                })?;
        }

        let output = child
            .wait_with_output()
            .map_err(|source| SmtError::SpawnFailed {
                solver: bin.to_string(),
                source,
            })?;

        let stdout = String::from_utf8_lossy(&output.stdout).to_string();
        let stderr = String::from_utf8_lossy(&output.stderr).to_string();
        if !output.status.success() && stdout.trim().is_empty() {
            return Err(SmtError::SolverFailed {
                solver: bin.to_string(),
                code: output.status.code().unwrap_or(-1),
                stderr,
            });
        }
        Ok(stdout)
    }

    /// **Mandatory Consistency Gate (`فحص الاتساق`):**
    /// Searches finite domains `|World| ∈ 1..=max_worlds`, `|Entity| ∈ 1..=max_entities`
    /// to synthesize an inhabited finite Kripke model satisfying all active premises.
    pub fn check_consistency(
        &self,
        module: &KripkeModule,
        excluded_premises: &[&str],
        extra_assertions: &[(&str, &ModalFormula)],
    ) -> Result<ConsistencyReport, SmtError> {
        let active: Vec<&NamedAssertion> = module
            .assertions
            .iter()
            .filter(|a| !excluded_premises.contains(&a.canonical_label.as_str()))
            .collect();

        // First check if unbounded premises are outright UNSAT (hidden contradiction!)
        let mut unbounded =
            emit_unbounded_header(module, true, self.solver == SolverKind::Z3);
        let mut wc = 0;
        for a in &active {
            let f = emit_formula_smt(module, &a.formula, "w0", &mut wc);
            unbounded.push_str(&format!("(assert (! {f} :named {}))\n", a.smt_label));
        }
        for (idx, (label, formula)) in extra_assertions.iter().enumerate() {
            let f = emit_formula_smt(module, formula, "w0", &mut wc);
            unbounded.push_str(&format!("(assert (! {f} :named p_extra_{idx})) ; {label}\n"));
        }
        unbounded.push_str("(check-sat)\n(get-unsat-core)\n");

        let unbounded_out = self.run_smt2(&unbounded)?;
        let status = first_status(&unbounded_out);
        if status == "unsat" {
            let core_ids = extract_unsat_core(&unbounded_out);
            let conflicts: Vec<String> = active
                .iter()
                .filter(|a| core_ids.contains(&a.smt_label))
                .map(|a| a.arabic_label.clone())
                .collect();
            let summary = format!(
                "فشل فحص الاتساق (تناقض خفي في المقدمات!): المقدمات المتعارضة: {}",
                if conflicts.is_empty() {
                    "مجموعة المقدمات".to_string()
                } else {
                    conflicts.join("، ")
                }
            );
            return Ok(ConsistencyReport {
                consistent: false,
                model: None,
                graph: None,
                arabic_summary: summary,
                conflicting_premises: conflicts,
            });
        }

        // Now synthesize a minimal inhabited finite Kripke model (|W| in 1..=3, |E| in 1..=6)
        let min_entities = module.entities.len().clamp(1, self.max_entities);
        let entity_sizes: Vec<usize> = (1..=self.max_entities)
            .filter(|&e| e >= 1)
            .collect();
        let _ = min_entities;

        if let Some(model) = self.find_finite_model(module, &active, extra_assertions, None, &entity_sizes)? {
            let graph = narrate_model_arabic(module, &model, "نموذج الاتساق (دفع التناقض الخفي)");
            let summary = format!("المقدمات متسقة وغير متناقضة.\n{}", graph.narrative_arabic);
            return Ok(ConsistencyReport {
                consistent: true,
                model: Some(model),
                graph: Some(graph),
                arabic_summary: summary,
                conflicting_premises: Vec::new(),
            });
        }

        Ok(ConsistencyReport {
            consistent: false,
            model: None,
            graph: None,
            arabic_summary: format!(
                "تعذّر إيجاد نموذج منتهٍ للمقدمات ضمن النطاق (≤ {} عوالم، ≤ {} ذوات).",
                self.max_worlds, self.max_entities
            ),
            conflicting_premises: Vec::new(),
        })
    }

    /// **Auto-Prover & Unsat-Core *Musadara* Analyzer (`تحقيق` + `فحص المصادرة`):**
    /// Checks `Premises ∧ ¬Conclusion`. Extracts minimal unsat core, reports unused premises,
    /// and raises `تحذير مصادرة` if any single premise alone entails the conclusion!
    pub fn verify_claim(
        &self,
        module: &KripkeModule,
        claim: &NamedClaim,
        excluded_premises: &[&str],
        extra_assertions: &[(&str, &ModalFormula)],
    ) -> Result<ValidityReport, SmtError> {
        let active: Vec<&NamedAssertion> = module
            .assertions
            .iter()
            .filter(|a| !excluded_premises.contains(&a.canonical_label.as_str()))
            .collect();

        let mut script = emit_unbounded_header(module, true, self.solver == SolverKind::Z3);
        let mut wc = 0;
        for a in &active {
            let f = emit_formula_smt(module, &a.formula, "w0", &mut wc);
            script.push_str(&format!(
                "; {}: {}\n(assert (! {f} :named {}))\n",
                a.kind.arabic_name(),
                a.arabic_label,
                a.smt_label
            ));
        }
        for (idx, (label, formula)) in extra_assertions.iter().enumerate() {
            let f = emit_formula_smt(module, formula, "w0", &mut wc);
            script.push_str(&format!(
                "; تقييد: {label}\n(assert (! {f} :named p_extra_{idx}))\n"
            ));
        }
        let claim_smt = emit_formula_smt(module, &claim.formula, "w0", &mut wc);
        script.push_str(&format!(
            "; نفي الدعوى: {}\n(assert (! (not {claim_smt}) :named neg_claim))\n",
            claim.arabic_label
        ));
        script.push_str("(check-sat)\n(get-unsat-core)\n");

        let out = self.run_smt2(&script)?;
        let status = first_status(&out);

        if status == "unsat" {
            let core = extract_unsat_core(&out);
            let mut premises_used = Vec::new();
            let mut premises_unused = Vec::new();
            for a in &active {
                if core.contains(&a.smt_label) {
                    premises_used.push(a.arabic_label.clone());
                } else {
                    premises_unused.push(a.arabic_label.clone());
                }
            }
            for (idx, (label, _)) in extra_assertions.iter().enumerate() {
                let tag = format!("p_extra_{idx}");
                if core.contains(&tag) {
                    premises_used.push((*label).to_string());
                } else {
                    premises_unused.push((*label).to_string());
                }
            }

            // Explicit Musadara (begging-the-question) audit:
            // Check whether ANY single premise alone entails the claim (or if 0 premises are needed)!
            let musadara_warning = self.detect_musadara(module, &active, extra_assertions, claim)?;

            let mut summary = format!(
                "الدعوى [{}] لازمة منطقياً عن المقدمات (الصحة الصورية متحققة؛ استُعملت {} مقدمة).",
                claim.arabic_label,
                premises_used.len()
            );
            if let Some(ref mw) = musadara_warning {
                summary.push('\n');
                summary.push_str(&mw.arabic_message);
            }

            Ok(ValidityReport {
                claim_arabic: claim.arabic_label.clone(),
                valid: true,
                solver_status: "unsat".into(),
                premises_used,
                premises_unused,
                musadara_warning,
                countermodel: None,
                countermodel_graph: None,
                arabic_summary: summary,
                smt_script: script,
            })
        } else {
            // Try to synthesize a minimal finite Kripke countermodel (Premises ∧ ¬Claim)
            let entity_sizes: Vec<usize> = (1..=self.max_entities).collect();
            let neg_claim = ModalFormula::Not(Box::new(claim.formula.clone()));
            let cm = self.find_finite_model(
                module,
                &active,
                extra_assertions,
                Some(&neg_claim),
                &entity_sizes,
            )?;
            let graph = cm.as_ref().map(|m| {
                narrate_model_arabic(
                    module,
                    m,
                    &format!("نقض / سند منع ضد الدعوى [{}]", claim.arabic_label),
                )
            });
            let summary = match &graph {
                Some(g) => format!(
                    "الدعوى [{}] لا تلزم منطقياً من المقدمات الحالية؛ وُجد نموذج مضاد:\n{}",
                    claim.arabic_label, g.narrative_arabic
                ),
                None => format!(
                    "الدعوى [{}] لم تثبت منطقياً من المقدمات الحالية (حالة المحرك: {status}).",
                    claim.arabic_label
                ),
            };
            Ok(ValidityReport {
                claim_arabic: claim.arabic_label.clone(),
                valid: false,
                solver_status: status,
                premises_used: Vec::new(),
                premises_unused: active.iter().map(|a| a.arabic_label.clone()).collect(),
                musadara_warning: None,
                countermodel: cm,
                countermodel_graph: graph,
                arabic_summary: summary,
                smt_script: script,
            })
        }
    }

    fn detect_musadara(
        &self,
        module: &KripkeModule,
        active: &[&NamedAssertion],
        extra_assertions: &[(&str, &ModalFormula)],
        claim: &NamedClaim,
    ) -> Result<Option<MusadaraWarning>, SmtError> {
        // Check 0-premise tautology first
        {
            let mut script = emit_unbounded_header(module, false, self.solver == SolverKind::Z3);
            let mut wc = 0;
            let claim_smt = emit_formula_smt(module, &claim.formula, "w0", &mut wc);
            script.push_str(&format!("(assert (not {claim_smt}))\n(check-sat)\n"));
            let out = self.run_smt2(&script)?;
            if first_status(&out) == "unsat" {
                return Ok(Some(MusadaraWarning {
                    single_entailing_premises: Vec::new(),
                    is_tautology: true,
                    arabic_message: format!(
                        "تحذير مصادرة / تحصيل حاصل: الدعوى [{}] صادقة منطقياً بذاتها دون حاجة إلى أي مقدمة!",
                        claim.arabic_label
                    ),
                }));
            }
        }

        // Check if any single premise alone entails the conclusion
        let mut single_culprits = Vec::new();
        for a in active {
            let mut script = emit_unbounded_header(module, false, self.solver == SolverKind::Z3);
            let mut wc = 0;
            let prem_smt = emit_formula_smt(module, &a.formula, "w0", &mut wc);
            let claim_smt = emit_formula_smt(module, &claim.formula, "w0", &mut wc);
            script.push_str(&format!("(assert {prem_smt})\n(assert (not {claim_smt}))\n(check-sat)\n"));
            let out = self.run_smt2(&script)?;
            if first_status(&out) == "unsat" {
                single_culprits.push(a.arabic_label.clone());
            }
        }
        for (label, formula) in extra_assertions {
            let mut script = emit_unbounded_header(module, false, self.solver == SolverKind::Z3);
            let mut wc = 0;
            let prem_smt = emit_formula_smt(module, formula, "w0", &mut wc);
            let claim_smt = emit_formula_smt(module, &claim.formula, "w0", &mut wc);
            script.push_str(&format!("(assert {prem_smt})\n(assert (not {claim_smt}))\n(check-sat)\n"));
            let out = self.run_smt2(&script)?;
            if first_status(&out) == "unsat" {
                single_culprits.push((*label).to_string());
            }
        }

        if !single_culprits.is_empty() {
            let list = single_culprits
                .iter()
                .map(|p| format!("[{p}]"))
                .collect::<Vec<_>>()
                .join("، ");
            Ok(Some(MusadaraWarning {
                single_entailing_premises: single_culprits,
                is_tautology: false,
                arabic_message: format!(
                    "تحذير مصادرة (مصادرة على المطلوب!): المقدمة المفردة {list} تستلزم وحدها الدعوى [{}] استلزاماً مباشراً دون بقية القياس!",
                    claim.arabic_label
                ),
            }))
        } else {
            Ok(None)
        }
    }

    /// **Countermodel Synthesizer (`منع [المقدمة]`):**
    /// Drops the contested premise and searches for a minimal finite Kripke countermodel
    /// proving what breaks when that premise is withheld (*سند المنع*).
    pub fn run_man(
        &self,
        module: &KripkeModule,
        premise_canonical: &str,
        claim_canonical: Option<&str>,
    ) -> Result<ManReport, SmtError> {
        let premise = module
            .find_assertion(premise_canonical)
            .ok_or_else(|| SmtError::PremiseNotFound {
                name: premise_canonical.to_string(),
            })?;
        let claim = match claim_canonical {
            Some(c) => module
                .find_claim(c)
                .ok_or_else(|| SmtError::ClaimNotFound {
                    name: c.to_string(),
                })?,
            None => module
                .claims
                .last()
                .ok_or_else(|| SmtError::ClaimNotFound {
                    name: "(لا توجد دعوى)".to_string(),
                })?,
        };

        let val = self.verify_claim(module, claim, &[premise.canonical_label.as_str()], &[])?;
        let essential = !val.valid;
        let solver_label = self.solver.binary_name().to_uppercase();
        let summary = if essential {
            match &val.countermodel_graph {
                Some(g) => format!(
                    "تم المنع بنجاح — المقدمة [{}] ضرورية للدعوى [{}]؛ عند إسقاطها اكتشف {solver_label} سند المنع الآتي:\n{}",
                    premise.arabic_label, claim.arabic_label, g.narrative_arabic
                ),
                None => format!(
                    "المقدمة [{}] ضرورية للدعوى [{}] (تعذّر إثبات الدعوى بدونها).",
                    premise.arabic_label, claim.arabic_label
                ),
            }
        } else {
            format!(
                "المقدمة [{}] غير ضرورية (زائدة): الدعوى [{}] لا تزال لازمة من بقية المقدمات حتى بعد إسقاطها!",
                premise.arabic_label, claim.arabic_label
            )
        };

        Ok(ManReport {
            dropped_premise_arabic: premise.arabic_label.clone(),
            claim_arabic: claim.arabic_label.clone(),
            premise_is_essential: essential,
            countermodel: val.countermodel,
            countermodel_graph: val.countermodel_graph,
            arabic_summary: summary,
        })
    }

    /// **Counterexample Search (`نقض [الدعوى]`):**
    /// Searches for any finite Kripke model satisfying ALL current premises while falsifying the claim.
    pub fn run_naqd(
        &self,
        module: &KripkeModule,
        claim_canonical: Option<&str>,
    ) -> Result<ValidityReport, SmtError> {
        let claim = match claim_canonical {
            Some(c) => module
                .find_claim(c)
                .ok_or_else(|| SmtError::ClaimNotFound {
                    name: c.to_string(),
                })?,
            None => module
                .claims
                .last()
                .ok_or_else(|| SmtError::ClaimNotFound {
                    name: "(لا توجد دعوى)".to_string(),
                })?,
        };
        self.verify_claim(module, claim, &[], &[])
    }

    /// ***Hashiya* Repair (`تقييد [المقدمة] بـ: ...`):**
    /// Replaces a contested premise with its qualified (*muqayyad*) version and re-verifies consistency + validity.
    pub fn run_taqyid(
        &self,
        module: &KripkeModule,
        premise_canonical: &str,
        qualification: &ModalFormula,
        claim_canonical: Option<&str>,
    ) -> Result<TaqyidReport, SmtError> {
        let claim = match claim_canonical {
            Some(c) => module
                .find_claim(c)
                .ok_or_else(|| SmtError::ClaimNotFound {
                    name: c.to_string(),
                })?,
            None => module
                .claims
                .last()
                .ok_or_else(|| SmtError::ClaimNotFound {
                    name: "(لا توجد دعوى)".to_string(),
                })?,
        };

        let (excluded, prem_arabic) = match module.find_assertion(premise_canonical) {
            Some(a) => (vec![a.canonical_label.as_str()], a.arabic_label.clone()),
            None => (Vec::new(), premise_canonical.to_string()),
        };

        let qual_label = format!("تقييد [{prem_arabic}]");
        let extra = vec![(qual_label.as_str(), qualification)];

        let consistency = self.check_consistency(module, &excluded, &extra)?;
        let validity = self.verify_claim(module, claim, &excluded, &extra)?;

        let summary = if consistency.consistent && validity.valid {
            format!(
                "نجح التقييد على [{}]: المقدمات المقيدة متسقة، والدعوى [{}] لازمة منطقياً بعد التقييد.",
                prem_arabic, claim.arabic_label
            )
        } else if !consistency.consistent {
            format!(
                "فشل التقييد على [{}]: القيد المضاف أدى إلى تناقض في المقدمات!",
                prem_arabic
            )
        } else {
            format!(
                "التقييد على [{}] متسق لكنه غير كافٍ لإلزام الدعوى [{}].",
                prem_arabic, claim.arabic_label
            )
        };

        Ok(TaqyidReport {
            premise_arabic: prem_arabic,
            claim_arabic: claim.arabic_label.clone(),
            consistency_after_repair: consistency,
            validity_after_repair: validity,
            arabic_summary: summary,
        })
    }

    fn find_finite_model(
        &self,
        module: &KripkeModule,
        active: &[&NamedAssertion],
        extra_assertions: &[(&str, &ModalFormula)],
        extra_neg_claim: Option<&ModalFormula>,
        entity_sizes: &[usize],
    ) -> Result<Option<FiniteKripkeModel>, SmtError> {
        // Iterate from smallest worlds and entities upward to find the minimal Kripke model.
        for num_worlds in 1..=self.max_worlds {
            for &num_entities in entity_sizes {
                let mut script = emit_bounded_header(module, num_worlds, num_entities);
                let mut wc = 0;
                for a in active {
                    let f = emit_formula_smt(module, &a.formula, "w0", &mut wc);
                    script.push_str(&format!("(assert {f}) ; {}\n", a.arabic_label));
                }
                for (label, formula) in extra_assertions {
                    let f = emit_formula_smt(module, formula, "w0", &mut wc);
                    script.push_str(&format!("(assert {f}) ; {label}\n"));
                }
                if let Some(nc) = extra_neg_claim {
                    let f = emit_formula_smt(module, nc, "w0", &mut wc);
                    script.push_str(&format!("(assert {f}) ; نفي الدعوى\n"));
                }

                let queries = build_model_value_queries(module, num_worlds, num_entities);
                script.push_str("(check-sat)\n");
                if !queries.is_empty() {
                    script.push_str(&format!("(get-value ({}))\n", queries.join(" ")));
                }

                let out = self.run_smt2(&script)?;
                if first_status(&out) == "sat" {
                    let sexprs = parse_sexprs(&out);
                    // First SExpr is `sat`, second (if queries non-empty) is the `((term val) ...)` list
                    let val_expr = sexprs.get(1).cloned().unwrap_or(SExpr::List(Vec::new()));
                    let model = FiniteKripkeModel::from_get_value_sexpr(
                        &val_expr,
                        num_worlds,
                        num_entities,
                        script,
                    );
                    return Ok(Some(model));
                }
            }
        }
        Ok(None)
    }
}

fn first_status(output: &str) -> String {
    for line in output.lines() {
        let trimmed = line.trim();
        if trimmed == "sat" || trimmed == "unsat" || trimmed == "unknown" {
            return trimmed.to_string();
        }
    }
    output
        .split_whitespace()
        .next()
        .unwrap_or("unknown")
        .to_string()
}

fn extract_unsat_core(output: &str) -> HashSet<String> {
    let mut core = HashSet::new();
    let sexprs = parse_sexprs(output);
    for expr in sexprs {
        if let SExpr::List(items) = expr {
            for item in items {
                if let SExpr::Atom(name) = item {
                    core.insert(name);
                }
            }
        }
    }
    core
}
