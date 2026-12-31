pub mod dawr;
pub mod ir;
pub mod lower;

pub use dawr::{DawrCycle, DawrKind, DawrReport, DependencyEdge, DependencyNode, analyze_dawr};
pub use ir::*;
pub use lower::{LowerError, infer_layer, load_and_lower_file, lower_single_document};

#[cfg(test)]
mod tests {
    use super::*;
    use razi_syntax::parse_document;

    #[test]
    fn lowers_shamsiyya_to_kripke_ir() {
        let src = r#"
ذات: [العالم] من [موجود].
حدّ: [واجب الوجود] هو ما ليس بـ[ممكن الوجود].
مقدمة [إمكان العالم]: [العالم] [ممكن الوجود] بالإمكان الخاص.
دعوى [نفي وجوب العالم]: [العالم] ليس [واجب الوجود] بالإمكان العام.
"#;
        let doc = parse_document("t.mntq", src).unwrap();
        let module = lower_single_document("t", "t.mntq", &doc);
        assert_eq!(module.entities.len(), 1);
        assert!(module.predicates.len() >= 3);
        assert_eq!(module.claims.len(), 1);
        let report = analyze_dawr(&module);
        assert!(!report.has_dawr);
    }

    #[test]
    fn detects_definitional_dawr_cycle() {
        let src = r#"
حدّ: [واجب الوجود] هو ما ليس بـ[ممكن الوجود].
حدّ: [ممكن الوجود] هو ما ليس بـ[واجب الوجود].
"#;
        let doc = parse_document("dawr_def.mntq", src).unwrap();
        let module = lower_single_document("dawr_def", "dawr_def.mntq", &doc);
        let report = analyze_dawr(&module);
        assert!(report.has_dawr);
        assert_eq!(report.cycles[0].kind, DawrKind::DefinitionalCycle);
    }

    #[test]
    fn detects_premise_dependency_dawr_cycle() {
        let src = r#"
مقدمة [ثبوت الصدق] بناء على [ثبوت المعجزة]: [الرسول] [صادق] بالضرورة.
مقدمة [ثبوت المعجزة] بناء على [ثبوت الصدق]: [الرسول] [مؤيد بالمعجزة] بالضرورة.
"#;
        let doc = parse_document("dawr_prem.mntq", src).unwrap();
        let module = lower_single_document("dawr_prem", "dawr_prem.mntq", &doc);
        let report = analyze_dawr(&module);
        assert!(report.has_dawr);
        assert_eq!(report.cycles[0].kind, DawrKind::PremiseDependencyCycle);
    }
}
