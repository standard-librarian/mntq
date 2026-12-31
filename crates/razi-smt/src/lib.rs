pub mod emitter;
pub mod model;
pub mod narrator;
pub mod solver;

pub use emitter::{emit_bounded_header, emit_formula_smt, emit_unbounded_header};
pub use model::FiniteKripkeModel;
pub use narrator::{AlloyEntityState, AlloyKripkeGraph, AlloyRelationEdge, AlloyWorld, narrate_model_arabic};
pub use solver::{
    ConsistencyReport, ManReport, MusadaraWarning, SmtEngine, SmtError, SolverKind, TaqyidReport,
    ValidityReport,
};

#[cfg(test)]
mod tests {
    use super::*;
    use razi_ir::lower_single_document;
    use razi_syntax::parse_document;

    #[test]
    fn z3_catches_inconsistent_premises() {
        let src = r#"
ذات: [العالم] من [موجود].
مقدمة [أ]: [العالم] [قديم] بالضرورة.
مقدمة [ب]: [العالم] ليس [قديم] بالضرورة.
"#;
        let doc = parse_document("inconsistent.mntq", src).unwrap();
        let module = lower_single_document("inc", "inconsistent.mntq", &doc);
        let engine = SmtEngine::default();
        let report = engine.check_consistency(&module, &[], &[]).unwrap();
        assert!(!report.consistent, "should catch hidden contradiction");
        assert_eq!(report.conflicting_premises.len(), 2);
    }

    #[test]
    fn z3_catches_musadara_begging_the_question() {
        let src = r#"
ذات: [الواجب] من [موجود].
مقدمة [العلم]: [الواجب] [عالم] بالضرورة.
مقدمة [الحياة]: [الواجب] [حي] بالضرورة.
مقدمة [مصادرة خفية]: [الواجب] ليس [كاذب] بالضرورة.
دعوى [استحالة الكذب]: [الواجب] ليس [كاذب] بالضرورة.
"#;
        let doc = parse_document("musadara.mntq", src).unwrap();
        let module = lower_single_document("musadara", "musadara.mntq", &doc);
        let engine = SmtEngine::default();
        let val = engine.verify_claim(&module, &module.claims[0], &[], &[]).unwrap();
        assert!(val.valid);
        let mw = val.musadara_warning.expect("must raise musadara warning");
        assert!(!mw.single_entailing_premises.is_empty());
        assert!(mw.arabic_message.contains("تحذير مصادرة"));
    }

    #[test]
    fn z3_discovers_brute_contingent_countermodel() {
        let src = r#"
ذات: [العالم].
مقدمة [إمكان العالم]: [العالم] [موجود] بالإمكان الخاص.
مقدمة [تحقق العالم]: [العالم] [موجود] بالفعل.
دعوى [وجود المرجح]: [العالم] [محتاج إلى] بعض [مرجّح] بالفعل.
"#;
        let doc = parse_document("brute.mntq", src).unwrap();
        let module = lower_single_document("brute", "brute.mntq", &doc);
        let engine = SmtEngine::default();
        let cons = engine.check_consistency(&module, &[], &[]).unwrap();
        assert!(cons.consistent);
        let naqd = engine.run_naqd(&module, None).unwrap();
        assert!(!naqd.valid, "brute contingent world should refute claim without PSR");
        let cm = naqd.countermodel.expect("should synthesize finite countermodel");
        assert!(cm.num_worlds >= 2, "SpecialPossible requires at least 2 worlds");
    }

    #[test]
    fn z3_discovers_two_world_kalam_lie_relation_countermodel() {
        let src = r#"
ذات: [الواجب] من [واجب الوجود].
ذات: [الكلام الأزلي].
ذات: [المضمون الكوني] من [مضمون].

مقدمة [حصر الصدق والكذب]: تقسيم (منفصلة حقيقية): كل [مضمون] إما [صادق] وإما [كاذب].
مقدمة [الكاذب مضمون]: كل [كاذب] [مضمون] بالضرورة.
مقدمة [شمول العلم]: [الواجب] [يعلم] كل [مضمون] بالضرورة.
مقدمة [إمكان المضمون]: [المضمون الكوني] [صادق] بالإمكان الخاص.
مقدمة [صدق الخبر بالفعل]: [المضمون الكوني] [صادق] بالفعل.
مقدمة [عدم الكذب بالفعل]: [الكلام الأزلي] لا [يخبر بـ] بعض [كاذب] بالفعل.
مقدمة [إخبار الكلام بالفعل]: [الكلام الأزلي] [يخبر بـ] [المضمون الكوني] بالفعل.
مقدمة [شمول الكلام للعلم]: كلما كان [الكلام الأزلي] [يخبر بـ] [مضمون] كان [صادق] بالضرورة.

دعوى [استحالة الكذب]: [الكلام الأزلي] لا [يخبر بـ] بعض [كاذب] بالضرورة.
"#;
        let doc = parse_document("kalam.mntq", src).unwrap();
        let module = lower_single_document("kalam", "kalam.mntq", &doc);
        let engine = SmtEngine::default();

        // 1. Consistency gate passes in 2 worlds
        let cons = engine.check_consistency(&module, &[], &[]).unwrap();
        assert!(cons.consistent, "full premises must be consistent: {}", cons.arabic_summary);

        // 2. Claim is valid without musadara
        let val = engine.verify_claim(&module, &module.claims[0], &[], &[]).unwrap();
        assert!(val.valid, "claim should be valid with full premises");
        assert!(val.musadara_warning.is_none(), "should not trigger musadara");

        // 3. Dropping [شمول الكلام للعلم] discovers a 2-world lie-relation countermodel!
        let man = engine
            .run_man(
                &module,
                &razi_syntax::normalize_arabic("شمول الكلام للعلم"),
                None,
            )
            .unwrap();
        assert!(man.premise_is_essential);
        let cm = man
            .countermodel
            .expect("Z3 must synthesize the 2-world lie-relation countermodel");
        assert!(
            cm.num_worlds >= 2,
            "countermodel must have at least 2 worlds (truth in w0, lie in w1)"
        );
    }

    #[test]
    fn parameterized_frames_k_refutes_t_and_daima_differs_from_daruriyya() {
        // 1. In frame K, □P does NOT entail P@w0 (K ⊬ T)
        let src_k = r#"
إطار: K
ذات: [العالم].
مقدمة [ضرورة]: [العالم] [موجود] بالضرورة.
دعوى [فعلية]: [العالم] [موجود] بالفعل.
"#;
        let doc_k = parse_document("k.mntq", src_k).unwrap();
        let mod_k = lower_single_document("k", "k.mntq", &doc_k);
        let z3 = SmtEngine::new(SolverKind::Z3);
        let naqd_k = z3.run_naqd(&mod_k, None).unwrap();
        assert!(!naqd_k.valid, "K frame must refute □P -> P@w0");
        let cm_k = naqd_k.countermodel.expect("should synthesize K countermodel");
        assert!(!cm_k.acc[0][0], "K countermodel must have non-reflexive w0");

        // 2. In frame S4, □P entails دائماً P, whereas دائماً P does NOT entail □P!
        let src_s4 = r#"
إطار: S4
ذات: [الواجب].
ذات: [الإنسان].
مقدمة [ضرورة الواجب]: [الواجب] [موجود] بالضرورة.
مقدمة [دوام التنفس]: [الإنسان] [متنفس] دائماً.
دعوى [الضرورة تستلزم الدوام]: [الواجب] [موجود] دائماً.
دعوى [الدوام يستلزم الضرورة]: [الإنسان] [متنفس] بالضرورة.
"#;
        let doc_s4 = parse_document("s4.mntq", src_s4).unwrap();
        let mod_s4 = lower_single_document("s4", "s4.mntq", &doc_s4);
        let v1 = z3.verify_claim(&mod_s4, &mod_s4.claims[0], &[], &[]).unwrap();
        assert!(v1.valid, "in S4, Necessary must entail Perpetual (temp ⊆ acc)");
        let v2 = z3.verify_claim(&mod_s4, &mod_s4.claims[1], &[], &[]).unwrap();
        assert!(!v2.valid, "in S4, Perpetual must NOT entail Necessary");
        assert!(
            v2.countermodel.as_ref().unwrap().num_worlds >= 2,
            "separation of temp and acc requires ≥ 2 worlds"
        );
    }

    #[test]
    fn cvc5_cross_solver_agrees_with_z3_on_validity_consistency_and_countermodels() {
        let src = r#"
ذات: [الواجب] من [واجب الوجود].
ذات: [الكلام الأزلي].
ذات: [المضمون الكوني] من [مضمون].

مقدمة [حصر الصدق والكذب]: تقسيم (منفصلة حقيقية): كل [مضمون] إما [صادق] وإما [كاذب].
مقدمة [الكاذب مضمون]: كل [كاذب] [مضمون] بالضرورة.
مقدمة [شمول العلم]: [الواجب] [يعلم] كل [مضمون] بالضرورة.
مقدمة [إمكان المضمون]: [المضمون الكوني] [صادق] بالإمكان الخاص.
مقدمة [صدق الخبر بالفعل]: [المضمون الكوني] [صادق] بالفعل.
مقدمة [عدم الكذب بالفعل]: [الكلام الأزلي] لا [يخبر بـ] بعض [كاذب] بالفعل.
مقدمة [إخبار الكلام بالفعل]: [الكلام الأزلي] [يخبر بـ] [المضمون الكوني] بالفعل.
مقدمة [شمول الكلام للعلم]: كلما كان [الكلام الأزلي] [يخبر بـ] [مضمون] كان [صادق] بالضرورة.

دعوى [استحالة الكذب]: [الكلام الأزلي] لا [يخبر بـ] بعض [كاذب] بالضرورة.
"#;
        let doc = parse_document("kalam_cvc5.mntq", src).unwrap();
        let module = lower_single_document("kalam_cvc5", "kalam_cvc5.mntq", &doc);

        let z3 = SmtEngine::new(SolverKind::Z3);
        let cvc5 = SmtEngine::new(SolverKind::Cvc5);

        let z3_cons = z3.check_consistency(&module, &[], &[]).unwrap();
        let cvc5_cons = cvc5.check_consistency(&module, &[], &[]).unwrap();
        assert_eq!(z3_cons.consistent, cvc5_cons.consistent);
        assert!(cvc5_cons.consistent);

        let z3_val = z3.verify_claim(&module, &module.claims[0], &[], &[]).unwrap();
        let cvc5_val = cvc5.verify_claim(&module, &module.claims[0], &[], &[]).unwrap();
        assert_eq!(z3_val.valid, cvc5_val.valid);
        assert!(cvc5_val.valid);
        assert!(cvc5_val.musadara_warning.is_none());

        let target = razi_syntax::normalize_arabic("شمول الكلام للعلم");
        let z3_man = z3.run_man(&module, &target, None).unwrap();
        let cvc5_man = cvc5.run_man(&module, &target, None).unwrap();
        assert_eq!(z3_man.premise_is_essential, cvc5_man.premise_is_essential);
        assert!(cvc5_man.premise_is_essential);
        assert!(cvc5_man.countermodel.as_ref().unwrap().num_worlds >= 2);
    }
}
