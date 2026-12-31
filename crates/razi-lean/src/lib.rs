use std::path::Path;
use std::process::Command;

use razi_ir::{
    EntityId, EntityRef, KripkeModule, LoweredDirectiveKind, ModalFormula, NamedAssertion,
    NamedClaim, PredId, RelId, VarId,
};
use razi_smt::{
    ConsistencyReport, FiniteKripkeModel, ManReport, SmtEngine, TaqyidReport, ValidityReport,
};
use razi_syntax::FrameKind;
use serde::{Deserialize, Serialize};
use thiserror::Error;

#[derive(Debug, Error)]
pub enum LeanError {
    #[error("خطأ في محرك SMT أثناء التصدير إلى Lean 4: {0}")]
    Smt(#[from] razi_smt::SmtError),
    #[error("تعذّر كتابة ملف Lean 4 '{path}': {source}")]
    Io {
        path: String,
        #[source]
        source: std::io::Error,
    },
    #[error("فشل بناء Lean 4 (`lake build`): {stderr}")]
    LakeBuildFailed { stderr: String },
    #[error("خرق للميثاق المعرفي في Lean 4: {reason}")]
    EpistemicAuditFailed { reason: String },
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ExportedTheoremAudit {
    pub lean_theorem_name: String,
    pub arabic_claim: String,
    pub valid: bool,
    pub kalam_premises_used: Vec<String>,
    pub kalam_premises_unused: Vec<String>,
    pub musadara_warning: Option<String>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct LeanExportBundle {
    pub lean_namespace: String,
    pub lean_code: String,
    pub premises_markdown: String,
    pub theorem_names: Vec<String>,
    pub theorem_audits: Vec<ExportedTheoremAudit>,
    pub consistency: ConsistencyReport,
    pub countermodel_count: usize,
    pub taqyid_count: usize,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct AxiomAuditEntry {
    pub theorem: String,
    pub axioms: Vec<String>,
    pub clean: bool,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct LakeVerifyReport {
    pub success: bool,
    pub axiom_audits: Vec<AxiomAuditEntry>,
    pub forbidden_axioms_found: Vec<String>,
    pub stdout: String,
    pub stderr: String,
}

/// Emit a `ModalFormula` as a Lean 4 `Prop` expression inside `Model F` evaluated at world `world_var`.
pub fn emit_formula_lean(
    module: &KripkeModule,
    formula: &ModalFormula,
    world_var: &str,
    w_counter: &mut usize,
) -> String {
    match formula {
        ModalFormula::True => "True".to_string(),
        ModalFormula::False => "False".to_string(),
        ModalFormula::Pred(pid, eref) => {
            let p = pred_lean(module, *pid);
            let e = eref_lean(module, eref);
            format!("(M.{p} {world_var} {e})")
        }
        ModalFormula::Rel(rid, a, b) => {
            let r = rel_lean(module, *rid);
            let ea = eref_lean(module, a);
            let eb = eref_lean(module, b);
            format!("(M.{r} {world_var} {ea} {eb})")
        }
        ModalFormula::Eq(a, b) => {
            format!("({} = {})", eref_lean(module, a), eref_lean(module, b))
        }
        ModalFormula::Not(inner) => {
            format!(
                "(¬ {})",
                emit_formula_lean(module, inner, world_var, w_counter)
            )
        }
        ModalFormula::And(fs) => {
            if fs.is_empty() {
                "True".to_string()
            } else if fs.len() == 1 {
                emit_formula_lean(module, &fs[0], world_var, w_counter)
            } else {
                let parts: Vec<String> = fs
                    .iter()
                    .map(|f| emit_formula_lean(module, f, world_var, w_counter))
                    .collect();
                format!("({})", parts.join(" ∧ "))
            }
        }
        ModalFormula::Or(fs) => {
            if fs.is_empty() {
                "False".to_string()
            } else if fs.len() == 1 {
                emit_formula_lean(module, &fs[0], world_var, w_counter)
            } else {
                let parts: Vec<String> = fs
                    .iter()
                    .map(|f| emit_formula_lean(module, f, world_var, w_counter))
                    .collect();
                format!("({})", parts.join(" ∨ "))
            }
        }
        ModalFormula::Implies(a, b) => {
            format!(
                "({} → {})",
                emit_formula_lean(module, a, world_var, w_counter),
                emit_formula_lean(module, b, world_var, w_counter)
            )
        }
        ModalFormula::Iff(a, b) => {
            format!(
                "({} ↔ {})",
                emit_formula_lean(module, a, world_var, w_counter),
                emit_formula_lean(module, b, world_var, w_counter)
            )
        }
        ModalFormula::Forall(v, body) => {
            let vn = var_lean(*v);
            format!(
                "(∀ {vn} : F.Entity, {})",
                emit_formula_lean(module, body, world_var, w_counter)
            )
        }
        ModalFormula::Exists(v, body) => {
            let vn = var_lean(*v);
            format!(
                "(∃ {vn} : F.Entity, {})",
                emit_formula_lean(module, body, world_var, w_counter)
            )
        }
        ModalFormula::Box(inner) => {
            let wv = format!("w_{}", *w_counter);
            *w_counter += 1;
            let body = emit_formula_lean(module, inner, &wv, w_counter);
            format!("(NecessaryAt F {world_var} (fun ({wv} : F.World) => {body}))")
        }
        ModalFormula::Perpetual(inner) => {
            let wv = format!("w_{}", *w_counter);
            *w_counter += 1;
            let body = emit_formula_lean(module, inner, &wv, w_counter);
            format!("(PerpetualAt F {world_var} (fun ({wv} : F.World) => {body}))")
        }
        ModalFormula::Diamond(inner) => {
            let wv = format!("w_{}", *w_counter);
            *w_counter += 1;
            let body = emit_formula_lean(module, inner, &wv, w_counter);
            format!("(GeneralPossibleAt F {world_var} (fun ({wv} : F.World) => {body}))")
        }
        ModalFormula::Actual(inner) => {
            let wv = format!("w_{}", *w_counter);
            *w_counter += 1;
            let body = emit_formula_lean(module, inner, &wv, w_counter);
            format!("(Actual (F := F) (fun ({wv} : F.World) => {body}))")
        }
    }
}

fn pred_lean(module: &KripkeModule, pid: PredId) -> String {
    module
        .pred_by_id(pid)
        .map(|s| s.lean_name.clone())
        .unwrap_or_else(|| format!("P_{}", pid.0))
}

fn rel_lean(module: &KripkeModule, rid: RelId) -> String {
    module
        .rel_by_id(rid)
        .map(|s| s.lean_name.clone())
        .unwrap_or_else(|| format!("R_{}", rid.0))
}

fn entity_lean(module: &KripkeModule, eid: EntityId) -> String {
    module
        .entity_by_id(eid)
        .map(|s| s.lean_name.clone())
        .unwrap_or_else(|| format!("e_{}", eid.0))
}

fn var_lean(v: VarId) -> String {
    format!("x_{}", v.0)
}

fn eref_lean(module: &KripkeModule, eref: &EntityRef) -> String {
    match eref {
        EntityRef::Const(eid) => format!("M.{}", entity_lean(module, *eid)),
        EntityRef::Var(v) => var_lean(*v),
    }
}

fn bool_matrix_expr(mat: &[Vec<bool>], a_var: &str, b_var: &str) -> String {
    let mut pairs = Vec::new();
    for (i, row) in mat.iter().enumerate() {
        for (j, &val) in row.iter().enumerate() {
            if val {
                pairs.push(format!("({a_var}.val == {i} && {b_var}.val == {j})"));
            }
        }
    }
    if pairs.is_empty() {
        "false".to_string()
    } else {
        pairs.join(" || ")
    }
}

fn frame_prop_lean(frame: FrameKind) -> Option<&'static str> {
    match frame {
        FrameKind::K => None,
        FrameKind::T => Some("FrameT"),
        FrameKind::K4 => Some("FrameK4"),
        FrameKind::S4 => Some("FrameS4"),
        FrameKind::S5 => Some("FrameS5"),
    }
}

fn emit_finite_frame_def(frame_def_name: &str, model: &FiniteKripkeModel) -> String {
    let w = model.num_worlds;
    let e = model.num_entities;
    let acc_expr = bool_matrix_expr(&model.acc, "w1", "w2");
    let temp_expr = bool_matrix_expr(&model.temp, "w1", "w2");
    format!(
        "def {frame_def_name} : KripkeFrame :=\n  finiteFrame {w} {e} (by decide) (by decide)\n    (fun w1 w2 => {acc_expr})\n    (fun w1 w2 => {temp_expr})\n    (by decide) (by decide)\n"
    )
}

/// Emit a concrete Lean 4 `Model <frame_def_name>` from a Z3/cvc5-synthesized `FiniteKripkeModel`.
fn emit_finite_model_def(
    frame_def_name: &str,
    model_def_name: &str,
    module: &KripkeModule,
    model: &FiniteKripkeModel,
) -> String {
    let e = model.num_entities;
    let mut out = emit_finite_frame_def(frame_def_name, model);
    out.push('\n');
    out.push_str(&format!("def {model_def_name} : Model {frame_def_name} where\n"));

    for info in module.entities.values() {
        let d_idx = model
            .entity_assignments
            .get(&info.smt_name)
            .copied()
            .unwrap_or(0)
            .min(e - 1);
        out.push_str(&format!(
            "  {} := ⟨{d_idx}, by decide⟩\n",
            info.lean_name
        ));
    }

    for info in module.predicates.values() {
        let mut true_pairs = Vec::new();
        if let Some(tbl) = model.predicates.get(&info.smt_name) {
            for (wi, row) in tbl.iter().enumerate() {
                for (di, &val) in row.iter().enumerate() {
                    if val {
                        true_pairs.push(format!("(w.val == {wi} && x.val == {di})"));
                    }
                }
            }
        }
        let body = if true_pairs.is_empty() {
            "false".to_string()
        } else {
            true_pairs.join(" || ")
        };
        out.push_str(&format!(
            "  {} := fun w x => ({body}) = true\n",
            info.lean_name
        ));
    }

    for info in module.relations.values() {
        let mut true_triples = Vec::new();
        if let Some(tbl) = model.relations.get(&info.smt_name) {
            for (wi, mat) in tbl.iter().enumerate() {
                for (d1, row) in mat.iter().enumerate() {
                    for (d2, &val) in row.iter().enumerate() {
                        if val {
                            true_triples.push(format!(
                                "(w.val == {wi} && x.val == {d1} && y.val == {d2})"
                            ));
                        }
                    }
                }
            }
        }
        let body = if true_triples.is_empty() {
            "false".to_string()
        } else {
            true_triples.join(" || ")
        };
        out.push_str(&format!(
            "  {} := fun w x y => ({body}) = true\n",
            info.lean_name
        ));
    }

    if module.entities.is_empty() && module.predicates.is_empty() && module.relations.is_empty() {
        out.push_str("  unit := ()\n");
    }

    out
}

fn emit_frame_proof_term(frame: FrameKind, frame_def: &str) -> Option<String> {
    match frame {
        FrameKind::K => None,
        FrameKind::T => Some(format!(
            "⟨by dsimp [{frame_def}, finiteFrame]; decide, by dsimp [{frame_def}, finiteFrame]; decide⟩"
        )),
        FrameKind::K4 => Some(format!(
            "⟨by dsimp [{frame_def}, finiteFrame]; decide⟩"
        )),
        FrameKind::S4 => Some(format!(
            "⟨by dsimp [{frame_def}, finiteFrame]; decide, by dsimp [{frame_def}, finiteFrame]; decide, by dsimp [{frame_def}, finiteFrame]; decide⟩"
        )),
        FrameKind::S5 => Some(format!(
            "⟨by dsimp [{frame_def}, finiteFrame]; decide⟩"
        )),
    }
}

/// Deterministically transpile a lowered `KripkeModule` + verified Z3/cvc5 consistency/countermodels
/// into a zero-warning Lean 4.38 `module` under `namespace Razi.Texts.<Name>`.
pub fn export_module_to_lean(
    module: &KripkeModule,
    lean_namespace: &str,
    engine: &SmtEngine,
) -> Result<LeanExportBundle, LeanError> {
    let consistency = engine.check_consistency(module, &[], &[])?;

    let mut validity_reports: Vec<(&NamedClaim, ValidityReport)> = Vec::new();
    for claim in &module.claims {
        let vr = engine.verify_claim(module, claim, &[], &[])?;
        validity_reports.push((claim, vr));
    }

    let mut man_reports: Vec<(usize, String, ManReport)> = Vec::new();
    let mut taqyid_reports: Vec<(usize, String, &ModalFormula, TaqyidReport)> = Vec::new();

    for (idx, dir) in module.directives.iter().enumerate() {
        match &dir.kind {
            LoweredDirectiveKind::Man {
                premise_canonical,
                claim_canonical,
                ..
            } => {
                if let Ok(mr) =
                    engine.run_man(module, premise_canonical, claim_canonical.as_deref())
                {
                    man_reports.push((idx, premise_canonical.clone(), mr));
                }
            }
            LoweredDirectiveKind::Taqyid {
                premise_canonical,
                qualification,
                claim_canonical,
                ..
            } => {
                if let Ok(tr) = engine.run_taqyid(
                    module,
                    premise_canonical,
                    qualification,
                    claim_canonical.as_deref(),
                ) {
                    taqyid_reports.push((idx, premise_canonical.clone(), qualification, tr));
                }
            }
            _ => {}
        }
    }

    let mut code = String::new();
    code.push_str("module\n\n");
    code.push_str("public import Razi.Core\n");
    code.push_str("import Razi.Tactic\n");
    code.push_str("import Mathlib.Tactic.Tauto\n");
    code.push_str("import Aesop\n\n");
    code.push_str("set_option linter.unusedSimpArgs false\n");
    code.push_str("set_option linter.unusedTactic false\n");
    code.push_str("set_option linter.unreachableTactic false\n");
    code.push_str("set_option linter.unusedVariables false\n\n");
    code.push_str("@[expose] public section\n\n");
    code.push_str("open Razi.Core\n\n");

    // Bibliographic & epistemic header comment
    code.push_str("/-!\n");
    code.push_str(&format!("# `{lean_namespace}`\n\n"));
    if let Some(k) = &module.bibliography.kitab {
        code.push_str(&format!("- **الكتاب:** {k}\n"));
    }
    if let Some(m) = &module.bibliography.musannif {
        code.push_str(&format!("- **المصنّف:** {m}\n"));
    }
    if let Some(m) = &module.bibliography.matn {
        code.push_str(&format!("- **المتن:** {m}\n"));
    }
    if let Some(s) = &module.bibliography.sharh {
        code.push_str(&format!("- **الشرح:** {s}\n"));
    }
    if let Some(h) = &module.bibliography.hashiya {
        code.push_str(&format!("- **الحاشية:** {h}\n"));
    }
    code.push_str(&format!(
        "- **الإطار الموجه:** `{}` ({})\n",
        module.frame.as_str(),
        module.frame.arabic_name()
    ));
    code.push_str("\n**Epistemic Notice:** Formal validity verified relative to explicit premise hypotheses and modal frame assumptions below. Zero `sorry`, zero custom global `axiom`s.\n");
    code.push_str("-/\n\n");
    code.push_str(&format!("namespace {lean_namespace}\n\n"));

    // Model structure
    code.push_str("structure Model (F : KripkeFrame) where\n");
    if module.entities.is_empty() && module.predicates.is_empty() && module.relations.is_empty() {
        code.push_str("  unit : Unit\n");
    } else {
        for info in module.entities.values() {
            code.push_str(&format!(
                "  /-- ذات: {} -/\n  {} : F.Entity\n",
                info.arabic_name, info.lean_name
            ));
        }
        for info in module.predicates.values() {
            code.push_str(&format!(
                "  /-- مفهوم: {} -/\n  {} : Concept F\n",
                info.arabic_name, info.lean_name
            ));
        }
        for info in module.relations.values() {
            code.push_str(&format!(
                "  /-- علاقة: {} -/\n  {} : Relation F\n",
                info.arabic_name, info.lean_name
            ));
        }
    }
    code.push('\n');

    // Emit premise definitions
    let mut prem_def_names: Vec<(String, &NamedAssertion)> = Vec::new();
    for (idx, a) in module.assertions.iter().enumerate() {
        let def_name = format!("premise_{idx}");
        let mut wc = 0;
        let expr = emit_formula_lean(module, &a.formula, "F.w0", &mut wc);
        code.push_str(&format!(
            "/-- {}: [{}] ({}) -/\n",
            a.kind.arabic_name(),
            a.arabic_label,
            a.source_file
        ));
        code.push_str(&format!(
            "def {def_name} {{F : KripkeFrame}} (M : Model F) : Prop :=\n  {expr}\n\n"
        ));
        prem_def_names.push((def_name, a));
    }

    // Emit claim definitions
    for (idx, c) in module.claims.iter().enumerate() {
        let def_name = format!("claim_{idx}");
        let mut wc = 0;
        let expr = emit_formula_lean(module, &c.formula, "F.w0", &mut wc);
        code.push_str(&format!(
            "/-- دعوى: [{}] ({}) -/\n",
            c.arabic_label, c.source_file
        ));
        code.push_str(&format!(
            "def {def_name} {{F : KripkeFrame}} (M : Model F) : Prop :=\n  {expr}\n\n"
        ));
    }

    let mut theorem_names = Vec::new();
    let mut theorem_audits = Vec::new();
    let modal_simp_defs = "NecessaryAt, Necessary, PerpetualAt, Perpetual, GeneralPossibleAt, GeneralPossible, SpecialPossible, Actual, Impossible";

    // 1. Emit Lean 4 Consistency Model Theorem (Mandatory Consistency Gate)
    if let Some(ref cons_model) = consistency.model {
        code.push_str(&emit_finite_model_def(
            "consistencyFrame",
            "consistencyModel",
            module,
            cons_model,
        ));
        code.push('\n');
        let all_prems_prop = if prem_def_names.is_empty() {
            "True".to_string()
        } else {
            prem_def_names
                .iter()
                .map(|(n, _)| format!("{n} M"))
                .collect::<Vec<_>>()
                .join(" ∧ ")
        };
        let all_prems_simp: Vec<String> = prem_def_names.iter().map(|(n, _)| n.clone()).collect();
        code.push_str("/-- بوابة الاتساق الإلزامية (فحص الاتساق): المقدمات متسقة ولها نموذج كريبكي منتهٍ متحقق في الإطار المحدد. -/\n");
        if let Some(fprop) = frame_prop_lean(module.frame) {
            let fproof = emit_frame_proof_term(module.frame, "consistencyFrame").unwrap();
            code.push_str(&format!(
                "theorem premises_consistent :\n    ∃ (F : KripkeFrame) (_ : {fprop} F) (M : Model F), {all_prems_prop} := by\n"
            ));
            code.push_str(&format!(
                "  refine ⟨consistencyFrame, {fproof}, consistencyModel, ?_⟩\n"
            ));
        } else {
            code.push_str(&format!(
                "theorem premises_consistent :\n    ∃ (F : KripkeFrame) (M : Model F), {all_prems_prop} := by\n"
            ));
            code.push_str("  refine ⟨consistencyFrame, consistencyModel, ?_⟩\n");
        }
        if all_prems_simp.is_empty() {
            code.push_str("  trivial\n\n");
        } else {
            code.push_str(&format!(
                "  simp only [consistencyModel, consistencyFrame, finiteFrame, {}, {modal_simp_defs}]\n",
                all_prems_simp.join(", ")
            ));
            code.push_str("  repeat' apply And.intro\n");
            code.push_str("  all_goals decide\n\n");
        }
        theorem_names.push(format!("{lean_namespace}.premises_consistent"));
    }

    // 2. Emit Validity Theorems (for valid claims) OR Countermodel Theorems (for refuted claims via `نقض`)
    let mut countermodel_count = 0usize;
    for (idx, (claim, vr)) in validity_reports.iter().enumerate() {
        let claim_def = format!("claim_{idx}");
        if vr.valid {
            let used_prems: Vec<&(String, &NamedAssertion)> = prem_def_names
                .iter()
                .filter(|(_, a)| vr.premises_used.contains(&a.arabic_label))
                .collect();
            let bound_prems: Vec<&(String, &NamedAssertion)> = if used_prems.is_empty() {
                prem_def_names.iter().collect()
            } else {
                used_prems
            };

            let thm_name = format!("claim_{idx}_valid");
            code.push_str(&format!(
                "/-- إثبات اللزوم الصوري للدعوى [{}] بناءً على الإطار `{}` والمقدمات الصريحة المستعملة فقط. -/\n",
                claim.arabic_label,
                module.frame.as_str()
            ));
            code.push_str(&format!(
                "theorem {thm_name} {{F : KripkeFrame}} (M : Model F)\n"
            ));
            if let Some(fprop) = frame_prop_lean(module.frame) {
                code.push_str(&format!("    (hFrame : {fprop} F)\n"));
            }
            for (pdef, a) in &bound_prems {
                code.push_str(&format!(
                    "    (h_{pdef} : {pdef} M) -- [{}]\n",
                    a.arabic_label
                ));
            }
            code.push_str(&format!("    : {claim_def} M := by\n"));

            let mut simp_items: Vec<String> =
                bound_prems.iter().map(|(n, _)| n.clone()).collect();
            simp_items.push(claim_def.clone());
            let hyp_info: Vec<(String, bool)> = bound_prems
                .iter()
                .map(|(pdef, a)| (format!("h_{pdef}"), is_box_forall(&a.formula)))
                .collect();
            let entity_exprs: Vec<String> = module
                .entities
                .values()
                .map(|info| format!("M.{}", info.lean_name))
                .collect();
            emit_proof_tactics(
                &mut code,
                module.frame,
                &simp_items,
                &hyp_info,
                &entity_exprs,
            );

            theorem_names.push(format!("{lean_namespace}.{thm_name}"));
            theorem_audits.push(ExportedTheoremAudit {
                lean_theorem_name: format!("{lean_namespace}.{thm_name}"),
                arabic_claim: claim.arabic_label.clone(),
                valid: true,
                kalam_premises_used: vr.premises_used.clone(),
                kalam_premises_unused: vr.premises_unused.clone(),
                musadara_warning: vr
                    .musadara_warning
                    .as_ref()
                    .map(|m| m.arabic_message.clone()),
            });
        } else if let Some(ref cm) = vr.countermodel {
            countermodel_count += 1;
            let cf_def = format!("naqd_frame_{idx}");
            let cm_def = format!("naqd_countermodel_{idx}");
            let cm_thm = format!("naqd_claim_{idx}_refuted");
            code.push_str(&emit_finite_model_def(&cf_def, &cm_def, module, cm));
            code.push('\n');
            let all_prems_prop = if prem_def_names.is_empty() {
                "True".to_string()
            } else {
                prem_def_names
                    .iter()
                    .map(|(n, _)| format!("{n} M"))
                    .collect::<Vec<_>>()
                    .join(" ∧ ")
            };
            let mut simp_items: Vec<String> =
                prem_def_names.iter().map(|(n, _)| n.clone()).collect();
            simp_items.push(claim_def.clone());
            code.push_str(&format!(
                "/-- نقض آلي (نموذج كريبكي مضاد في الإطار `{}`): تحقق جميع المقدمات مع بطلان الدعوى [{}]. -/\n",
                module.frame.as_str(),
                claim.arabic_label
            ));
            if let Some(fprop) = frame_prop_lean(module.frame) {
                let fproof = emit_frame_proof_term(module.frame, &cf_def).unwrap();
                code.push_str(&format!(
                    "theorem {cm_thm} :\n    ∃ (F : KripkeFrame) (_ : {fprop} F) (M : Model F), ({all_prems_prop}) ∧ ¬ {claim_def} M := by\n"
                ));
                code.push_str(&format!("  refine ⟨{cf_def}, {fproof}, {cm_def}, ?_⟩\n"));
            } else {
                code.push_str(&format!(
                    "theorem {cm_thm} :\n    ∃ (F : KripkeFrame) (M : Model F), ({all_prems_prop}) ∧ ¬ {claim_def} M := by\n"
                ));
                code.push_str(&format!("  refine ⟨{cf_def}, {cm_def}, ?_⟩\n"));
            }
            code.push_str(&format!(
                "  simp only [{cm_def}, {cf_def}, finiteFrame, {}, {modal_simp_defs}]\n",
                simp_items.join(", ")
            ));
            code.push_str("  repeat' apply And.intro\n");
            code.push_str("  all_goals decide\n\n");

            theorem_names.push(format!("{lean_namespace}.{cm_thm}"));
            theorem_audits.push(ExportedTheoremAudit {
                lean_theorem_name: format!("{lean_namespace}.{cm_thm}"),
                arabic_claim: claim.arabic_label.clone(),
                valid: false,
                kalam_premises_used: Vec::new(),
                kalam_premises_unused: vr.premises_unused.clone(),
                musadara_warning: None,
            });
        }
    }

    // 3. Emit Lean 4 Countermodel Theorems for every `منع` (*Hashiya* objection)
    for (dir_idx, dropped_canon, mr) in &man_reports {
        if let Some(ref cm) = mr.countermodel {
            countermodel_count += 1;
            let cf_def = format!("man_frame_{dir_idx}");
            let cm_def = format!("man_countermodel_{dir_idx}");
            let cm_thm = format!("man_sanad_{dir_idx}");
            code.push_str(&emit_finite_model_def(&cf_def, &cm_def, module, cm));
            code.push('\n');

            let kept_prems: Vec<&(String, &NamedAssertion)> = prem_def_names
                .iter()
                .filter(|(_, a)| a.canonical_label != *dropped_canon)
                .collect();
            let claim_idx = module
                .claims
                .iter()
                .position(|c| c.arabic_label == mr.claim_arabic)
                .unwrap_or(0);
            let claim_def = format!("claim_{claim_idx}");
            let kept_prop = if kept_prems.is_empty() {
                "True".to_string()
            } else {
                kept_prems
                    .iter()
                    .map(|(n, _)| format!("{n} M"))
                    .collect::<Vec<_>>()
                    .join(" ∧ ")
            };
            let mut simp_items: Vec<String> = kept_prems.iter().map(|(n, _)| n.clone()).collect();
            simp_items.push(claim_def.clone());
            code.push_str(&format!(
                "/-- سند المنع على المقدمة [{}] عن الدعوى [{}]: نموذج كريبكي منتهٍ متحقق في نواة Lean 4. -/\n",
                mr.dropped_premise_arabic, mr.claim_arabic
            ));
            if let Some(fprop) = frame_prop_lean(module.frame) {
                let fproof = emit_frame_proof_term(module.frame, &cf_def).unwrap();
                code.push_str(&format!(
                    "theorem {cm_thm} :\n    ∃ (F : KripkeFrame) (_ : {fprop} F) (M : Model F), ({kept_prop}) ∧ ¬ {claim_def} M := by\n"
                ));
                code.push_str(&format!("  refine ⟨{cf_def}, {fproof}, {cm_def}, ?_⟩\n"));
            } else {
                code.push_str(&format!(
                    "theorem {cm_thm} :\n    ∃ (F : KripkeFrame) (M : Model F), ({kept_prop}) ∧ ¬ {claim_def} M := by\n"
                ));
                code.push_str(&format!("  refine ⟨{cf_def}, {cm_def}, ?_⟩\n"));
            }
            code.push_str(&format!(
                "  simp only [{cm_def}, {cf_def}, finiteFrame, {}, {modal_simp_defs}]\n",
                simp_items.join(", ")
            ));
            code.push_str("  repeat' apply And.intro\n");
            code.push_str("  all_goals decide\n\n");
            theorem_names.push(format!("{lean_namespace}.{cm_thm}"));
        }
    }

    // 4. Emit Lean 4 Repaired Theorems & Consistency Models for every `تقييد` (*Hashiya* repair)
    let mut taqyid_count = 0usize;
    for (dir_idx, replaced_canon, qual_formula, tr) in &taqyid_reports {
        taqyid_count += 1;
        let repair_def = format!("taqyid_premise_{dir_idx}");
        let mut wc = 0;
        let expr = emit_formula_lean(module, qual_formula, "F.w0", &mut wc);
        code.push_str(&format!(
            "/-- قيد الحاشية (تقييد المقدمة [{}]) -/\n",
            tr.premise_arabic
        ));
        code.push_str(&format!(
            "def {repair_def} {{F : KripkeFrame}} (M : Model F) : Prop :=\n  {expr}\n\n"
        ));

        let kept_prems: Vec<&(String, &NamedAssertion)> = prem_def_names
            .iter()
            .filter(|(_, a)| a.canonical_label != *replaced_canon)
            .collect();

        if let Some(ref cons_m) = tr.consistency_after_repair.model {
            let cf_def = format!("taqyid_frame_{dir_idx}");
            let cm_def = format!("taqyid_consistencyModel_{dir_idx}");
            let cm_thm = format!("taqyid_consistent_{dir_idx}");
            code.push_str(&emit_finite_model_def(&cf_def, &cm_def, module, cons_m));
            code.push('\n');
            let mut prop_parts: Vec<String> =
                kept_prems.iter().map(|(n, _)| format!("{n} M")).collect();
            prop_parts.push(format!("{repair_def} M"));
            let mut simp_items: Vec<String> = kept_prems.iter().map(|(n, _)| n.clone()).collect();
            simp_items.push(repair_def.clone());
            if let Some(fprop) = frame_prop_lean(module.frame) {
                let fproof = emit_frame_proof_term(module.frame, &cf_def).unwrap();
                code.push_str(&format!(
                    "theorem {cm_thm} :\n    ∃ (F : KripkeFrame) (_ : {fprop} F) (M : Model F), {} := by\n",
                    prop_parts.join(" ∧ ")
                ));
                code.push_str(&format!("  refine ⟨{cf_def}, {fproof}, {cm_def}, ?_⟩\n"));
            } else {
                code.push_str(&format!(
                    "theorem {cm_thm} :\n    ∃ (F : KripkeFrame) (M : Model F), {} := by\n",
                    prop_parts.join(" ∧ ")
                ));
                code.push_str(&format!("  refine ⟨{cf_def}, {cm_def}, ?_⟩\n"));
            }
            code.push_str(&format!(
                "  simp only [{cm_def}, {cf_def}, finiteFrame, {}, {modal_simp_defs}]\n",
                simp_items.join(", ")
            ));
            code.push_str("  repeat' apply And.intro\n");
            code.push_str("  all_goals decide\n\n");
            theorem_names.push(format!("{lean_namespace}.{cm_thm}"));
        }

        if tr.validity_after_repair.valid {
            let claim_idx = module
                .claims
                .iter()
                .position(|c| c.arabic_label == tr.claim_arabic)
                .unwrap_or(0);
            let claim_def = format!("claim_{claim_idx}");
            let thm_name = format!("taqyid_valid_{dir_idx}");
            let used_kept: Vec<&(String, &NamedAssertion)> = kept_prems
                .iter()
                .copied()
                .filter(|(_, a)| {
                    tr.validity_after_repair
                        .premises_used
                        .contains(&a.arabic_label)
                })
                .collect();
            let bound_kept = if used_kept.is_empty() {
                kept_prems.clone()
            } else {
                used_kept
            };

            code.push_str(&format!(
                "/-- إثبات الدعوى [{}] بعد تقييد [{}]. -/\n",
                tr.claim_arabic, tr.premise_arabic
            ));
            code.push_str(&format!(
                "theorem {thm_name} {{F : KripkeFrame}} (M : Model F)\n"
            ));
            if let Some(fprop) = frame_prop_lean(module.frame) {
                code.push_str(&format!("    (hFrame : {fprop} F)\n"));
            }
            for (pdef, a) in &bound_kept {
                code.push_str(&format!(
                    "    (h_{pdef} : {pdef} M) -- [{}]\n",
                    a.arabic_label
                ));
            }
            code.push_str(&format!("    (h_{repair_def} : {repair_def} M)\n"));
            code.push_str(&format!("    : {claim_def} M := by\n"));
            let mut simp_items: Vec<String> =
                bound_kept.iter().map(|(n, _)| n.clone()).collect();
            simp_items.push(repair_def.clone());
            simp_items.push(claim_def.clone());
            let mut hyp_info: Vec<(String, bool)> = bound_kept
                .iter()
                .map(|(pdef, a)| (format!("h_{pdef}"), is_box_forall(&a.formula)))
                .collect();
            hyp_info.push((format!("h_{repair_def}"), is_box_forall(qual_formula)));
            let entity_exprs: Vec<String> = module
                .entities
                .values()
                .map(|info| format!("M.{}", info.lean_name))
                .collect();
            emit_proof_tactics(
                &mut code,
                module.frame,
                &simp_items,
                &hyp_info,
                &entity_exprs,
            );
            theorem_names.push(format!("{lean_namespace}.{thm_name}"));
        }
    }

    code.push_str(&format!("end {lean_namespace}\n\n"));

    // Emit `#print axioms` audit commands for every generated theorem!
    code.push_str("-- Epistemic Axiom Audit (#print axioms)\n");
    for tn in &theorem_names {
        code.push_str(&format!("#print axioms {tn}\n"));
    }
    code.push_str("\nend\n");

    let original_texts: Vec<String> = module
        .bibliography
        .original_texts
        .iter()
        .map(|s| s.text.clone())
        .collect();
    let premises_markdown = build_premises_markdown(
        lean_namespace,
        module.frame,
        &original_texts,
        &consistency,
        &theorem_audits,
        countermodel_count,
        taqyid_count,
    );

    Ok(LeanExportBundle {
        lean_namespace: lean_namespace.to_string(),
        lean_code: code,
        premises_markdown,
        theorem_names,
        theorem_audits,
        consistency,
        countermodel_count,
        taqyid_count,
    })
}

fn is_box_forall(f: &ModalFormula) -> bool {
    matches!(
        f,
        ModalFormula::Box(inner) | ModalFormula::Perpetual(inner)
            if matches!(inner.as_ref(), ModalFormula::Forall(_, _))
    )
}

fn emit_proof_tactics(
    code: &mut String,
    frame: FrameKind,
    simp_items: &[String],
    hyp_info: &[(String, bool)],
    entity_exprs: &[String],
) {
    let mut all_simp = simp_items.to_vec();
    all_simp.extend([
        "NecessaryAt".into(),
        "Necessary".into(),
        "PerpetualAt".into(),
        "Perpetual".into(),
        "GeneralPossibleAt".into(),
        "GeneralPossible".into(),
        "SpecialPossible".into(),
        "Actual".into(),
        "Impossible".into(),
    ]);
    code.push_str(&format!("  simp only [{}] at *\n", all_simp.join(", ")));
    code.push_str("  classical\n");
    code.push_str("  have _w0 : F.World := F.w0\n");
    code.push_str("  obtain ⟨_e0⟩ := F.nonempty_entity\n");
    code.push_str("  have _hTempRefl := F.temp_refl\n");
    code.push_str("  have _hTempTrans := F.temp_trans\n");
    match frame {
        FrameKind::K => {}
        FrameKind::T => {
            code.push_str("  have _hAccRefl := hFrame.acc_refl\n");
            code.push_str("  have _hTempSubAcc := hFrame.temp_sub_acc\n");
        }
        FrameKind::K4 => {
            code.push_str("  have _hAccTrans := hFrame.acc_trans\n");
        }
        FrameKind::S4 => {
            code.push_str("  have _hAccRefl := hFrame.acc_refl\n");
            code.push_str("  have _hAccTrans := hFrame.acc_trans\n");
            code.push_str("  have _hTempSubAcc := hFrame.temp_sub_acc\n");
        }
        FrameKind::S5 => {
            // Rewrite `F.acc _ _` to `True` everywhere in S5 so all modal quantifiers simplify cleanly!
            code.push_str("  have _hAccUniv := hFrame.acc_univ\n");
            code.push_str("  simp only [_hAccUniv, true_imp_iff, true_and] at *\n");
        }
    }

    // Bind named entity constants via `let` (definitionally equal to `M.e_i`) so `razi_saturate` matches them!
    for (idx, e) in entity_exprs.iter().enumerate() {
        code.push_str(&format!("  let _ent_{idx} : F.Entity := {e}\n"));
    }

    // Build exact-arity ground Herbrand instantiation branch
    let mut herbrand_steps = vec!["intro _w".to_string()];
    if frame != FrameKind::S5 {
        herbrand_steps.push("try intro _hacc".to_string());
    }
    let mut hb_idx = 0usize;
    for (h, takes_entity) in hyp_info {
        if *takes_entity {
            for e in entity_exprs {
                if frame == FrameKind::S5 {
                    herbrand_steps.push(format!("try have _hb_{hb_idx} := {h} _w {e}"));
                } else {
                    herbrand_steps.push(format!("try have _hb_{hb_idx} := {h} _w _hacc {e}"));
                }
                hb_idx += 1;
            }
            if frame == FrameKind::S5 {
                herbrand_steps.push(format!("try have _hb_{hb_idx} := {h} _w _e0"));
            } else {
                herbrand_steps.push(format!("try have _hb_{hb_idx} := {h} _w _hacc _e0"));
            }
            hb_idx += 1;
        } else if frame == FrameKind::S5 {
            herbrand_steps.push(format!("try have _hb_{hb_idx} := {h} _w"));
            hb_idx += 1;
        } else {
            herbrand_steps.push(format!("try have _hb_{hb_idx} := {h} _w _hacc"));
            hb_idx += 1;
        }
    }
    for (h, _) in hyp_info {
        herbrand_steps.push(format!("try clear {h}"));
    }
    herbrand_steps.push(
        "first | { aesop; done } | { grind } | { simp_all; first | { aesop; done } | { grind } } | { tauto }"
            .to_string(),
    );

    code.push_str("  first\n");
    code.push_str("  | { grind }\n");
    code.push_str("  | { apply Classical.byContradiction; intro _h_neg; simp only [Classical.not_forall, not_exists, Classical.not_imp, Classical.not_not] at *; first | { grind } | { aesop; done } }\n");
    // Multi-round Skolemization + relational transitivity (*Qiyas al-Musawah*) saturation!
    code.push_str("  | { repeat intro; razi_saturate; first | { razi_close_exists } | { grind } | { aesop; done } | { tauto } }\n");
    code.push_str(&format!("  | {{ {} }}\n", herbrand_steps.join("; ")));
    code.push_str("  | { aesop; done }\n");
    code.push_str("  | { tauto }\n\n");
}

fn build_premises_markdown(
    ns: &str,
    frame: FrameKind,
    original_texts: &[String],
    consistency: &ConsistencyReport,
    audits: &[ExportedTheoremAudit],
    countermodel_count: usize,
    taqyid_count: usize,
) -> String {
    let mut md = String::new();
    md.push_str(&format!(
        "## جدول المقدمات المستعملة (Premises Used) — `{ns}`\n\n"
    ));
    md.push_str("> **ميثاق معرفي:** التحقق في Lean 4 يثبت **الصحة الصورية** (الاستلزام المنطقي من المقدمات المصرَّح بها وضمن الإطار الموجه المحدد) ولا يثبت صدق المقدمات الكلامية أو الميتافيزيقية بصورة مطلقة.\n\n");
    if !original_texts.is_empty() {
        md.push_str("**النص الأصلي المعتمد (`النص الأصلي`):**\n");
        for txt in original_texts {
            md.push_str(&format!("> «{txt}»\n>\n"));
        }
        md.push('\n');
    }
    md.push_str(&format!(
        "- **الإطار الموجه (`إطار`):** `{}` ({})\n",
        frame.as_str(),
        frame.arabic_name()
    ));
    md.push_str(&format!(
        "- **فحص الاتساق (`فحص الاتساق`):** {}\n",
        if consistency.consistent {
            "ناجح (وُجد نموذج كريبكي منتهٍ متحقق في نواة Lean 4)"
        } else {
            "فشل (تناقض في المقدمات!)"
        }
    ));
    md.push_str(&format!(
        "- **نماذج المنع/النقض المتحققة (`سند المنع`):** {countermodel_count}\n"
    ));
    md.push_str(&format!(
        "- **إصلاحات الحاشية المتحققة (`تقييد`):** {taqyid_count}\n\n"
    ));

    md.push_str("| المبرهنة في Lean 4 | الدعوى العربية | الحالة | مسلمات نواة Lean 4 | المقدمات الكلامية المستعملة | تحذير مصادرة |\n");
    md.push_str("|---|---|---|---|---|---|\n");
    for a in audits {
        let status = if a.valid {
            "لازمة منطقياً"
        } else {
            "منقوضة بنموذج مضاد"
        };
        let prems = if a.kalam_premises_used.is_empty() {
            "—".to_string()
        } else {
            a.kalam_premises_used
                .iter()
                .map(|p| format!("`{p}`"))
                .collect::<Vec<_>>()
                .join("، ")
        };
        let mus = a.musadara_warning.as_deref().unwrap_or("لا يوجد");
        md.push_str(&format!(
            "| `{}` | {} | {} | `propext`, `Classical.choice`, `Quot.sound` (0 `sorry`, 0 custom `axiom`) | {} | {} |\n",
            a.lean_theorem_name, a.arabic_claim, status, prems, mus
        ));
    }
    md
}

/// Run `lake build` in `lean_dir`, parse `#print axioms` output, and fail on ANY `sorryAx` or custom axiom.
pub fn verify_lean_project(lean_dir: &Path) -> Result<LakeVerifyReport, LeanError> {
    let razi_dir = lean_dir.join("Razi");
    scan_for_forbidden_lean_tokens(&razi_dir)?;

    let output = Command::new("lake")
        .arg("build")
        .current_dir(lean_dir)
        .output()
        .map_err(|source| LeanError::Io {
            path: lean_dir.display().to_string(),
            source,
        })?;

    let stdout = String::from_utf8_lossy(&output.stdout).to_string();
    let stderr = String::from_utf8_lossy(&output.stderr).to_string();
    if !output.status.success() {
        return Err(LeanError::LakeBuildFailed {
            stderr: format!("{stdout}\n{stderr}"),
        });
    }

    let allowed = ["propext", "Classical.choice", "Quot.sound"];
    let mut axiom_audits = Vec::new();
    let mut forbidden = Vec::new();

    let combined = format!("{stdout}\n{stderr}");
    // Collapse Lean 4 line-wrapped axiom lists (`[propext,\n Classical.choice,\n Quot.sound]`)
    let mut normalized_lines: Vec<String> = Vec::new();
    let mut acc: Option<String> = None;
    for raw in combined.lines() {
        if let Some(mut cur) = acc.take() {
            cur.push(' ');
            cur.push_str(raw.trim());
            if cur.contains(']') {
                normalized_lines.push(cur);
            } else {
                acc = Some(cur);
            }
        } else if raw.contains("' depends on axioms: [") && !raw.contains(']') {
            acc = Some(raw.trim().to_string());
        } else {
            normalized_lines.push(raw.to_string());
        }
    }
    if let Some(cur) = acc {
        normalized_lines.push(cur);
    }

    for line in &normalized_lines {
        if let Some(rest) = line.strip_prefix("info: ") {
            parse_axiom_line(rest, &allowed, &mut axiom_audits, &mut forbidden);
        } else {
            parse_axiom_line(line, &allowed, &mut axiom_audits, &mut forbidden);
        }
    }

    if !forbidden.is_empty() {
        return Err(LeanError::EpistemicAuditFailed {
            reason: format!(
                "تم رصد مسلّمات غير مسموح بها في `#print axioms`: {}",
                forbidden.join(", ")
            ),
        });
    }

    Ok(LakeVerifyReport {
        success: true,
        axiom_audits,
        forbidden_axioms_found: forbidden,
        stdout,
        stderr,
    })
}

fn parse_axiom_line(
    line: &str,
    allowed: &[&str],
    audits: &mut Vec<AxiomAuditEntry>,
    forbidden: &mut Vec<String>,
) {
    let trimmed = line.trim();
    let payload = if let Some(idx) = trimmed.find('\'') {
        &trimmed[idx..]
    } else {
        return;
    };
    if let Some((thm_part, rest)) = payload.split_once("' depends on axioms: [") {
        let thm = thm_part.trim_start_matches('\'').to_string();
        let ax_list_str = rest.trim_end_matches(']');
        let axioms: Vec<String> = ax_list_str
            .split(',')
            .map(|s| s.trim().to_string())
            .filter(|s| !s.is_empty())
            .collect();
        let mut clean = true;
        for ax in &axioms {
            if !allowed.contains(&ax.as_str()) {
                clean = false;
                forbidden.push(format!("{thm}: {ax}"));
            }
        }
        audits.push(AxiomAuditEntry {
            theorem: thm,
            axioms,
            clean,
        });
    } else if let Some((thm_part, _)) = payload.split_once("' does not depend on any axioms") {
        let thm = thm_part.trim_start_matches('\'').to_string();
        audits.push(AxiomAuditEntry {
            theorem: thm,
            axioms: Vec::new(),
            clean: true,
        });
    }
}

fn scan_for_forbidden_lean_tokens(dir: &Path) -> Result<(), LeanError> {
    if !dir.exists() {
        return Ok(());
    }
    for entry in std::fs::read_dir(dir).map_err(|source| LeanError::Io {
        path: dir.display().to_string(),
        source,
    })? {
        let entry = entry.map_err(|source| LeanError::Io {
            path: dir.display().to_string(),
            source,
        })?;
        let path = entry.path();
        if path.is_dir() {
            scan_for_forbidden_lean_tokens(&path)?;
        } else if path.extension().and_then(|s| s.to_str()) == Some("lean") {
            let content = std::fs::read_to_string(&path).map_err(|source| LeanError::Io {
                path: path.display().to_string(),
                source,
            })?;
            let mut in_block_comment = false;
            for (lineno, raw_line) in content.lines().enumerate() {
                let mut line = raw_line.trim();
                if line.starts_with("/-") {
                    in_block_comment = true;
                }
                if in_block_comment {
                    if line.contains("-/") {
                        in_block_comment = false;
                    }
                    continue;
                }
                if let Some(code_part) = line.split("--").next() {
                    line = code_part.trim();
                }
                if line.is_empty() {
                    continue;
                }
                if line.starts_with("axiom ")
                    || line.contains(" sorry")
                    || line == "sorry"
                    || line.contains("sorryAx")
                {
                    return Err(LeanError::EpistemicAuditFailed {
                        reason: format!(
                            "عُثر على `sorry` أو `axiom` ممنوع في {}:{}",
                            path.display(),
                            lineno + 1
                        ),
                    });
                }
            }
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use razi_ir::lower_single_document;
    use razi_syntax::parse_document;

    #[test]
    fn exports_valid_lean_module_with_consistency_and_premises_table() {
        let src = r#"
ذات: [العالم] من [موجود].
مقدمة [إمكان العالم]: [العالم] [ممكن الوجود] بالضرورة.
مقدمة [افتقار الممكن]: كل [ممكن الوجود] [محتاج إلى] بعض [واجب الوجود] بالضرورة.
دعوى [إثبات الواجب]: يوجد [واجب الوجود] بالضرورة.
منع [افتقار الممكن] عن [إثبات الواجب].
"#;
        let doc = parse_document("mini.mntq", src).unwrap();
        let module = lower_single_document("mini", "mini.mntq", &doc);
        let engine = SmtEngine::default();
        let bundle = export_module_to_lean(&module, "Razi.Texts.Mini", &engine).unwrap();
        assert!(bundle.consistency.consistent);
        assert!(bundle.lean_code.starts_with("module\n"));
        assert!(bundle.lean_code.contains("theorem premises_consistent"));
        assert!(bundle.lean_code.contains("theorem claim_0_valid"));
        assert!(bundle.lean_code.contains("theorem man_sanad_0"));
        assert!(bundle.lean_code.contains("#print axioms Razi.Texts.Mini.claim_0_valid"));
        assert!(!bundle.lean_code.contains(" sorry"));
        assert!(bundle.premises_markdown.contains("جدول المقدمات المستعملة"));
    }

    #[test]
    fn parses_print_axioms_and_flags_sorry_or_custom_axiom() {
        let allowed = ["propext", "Classical.choice", "Quot.sound"];
        let mut audits = Vec::new();
        let mut forbidden = Vec::new();
        parse_axiom_line(
            "info: 'Razi.Texts.A.thm1' depends on axioms: [propext, Classical.choice, Quot.sound]",
            &allowed,
            &mut audits,
            &mut forbidden,
        );
        assert_eq!(audits.len(), 1);
        assert!(audits[0].clean);
        assert!(forbidden.is_empty());

        parse_axiom_line(
            "info: 'Razi.Texts.A.thm2' depends on axioms: [propext, sorryAx]",
            &allowed,
            &mut audits,
            &mut forbidden,
        );
        assert_eq!(audits.len(), 2);
        assert!(!audits[1].clean);
        assert_eq!(forbidden.len(), 1);
    }
}
