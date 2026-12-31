pub mod ast;
pub mod error;
pub mod lexer;
pub mod parser;

pub use ast::*;
pub use error::SyntaxError;
pub use parser::parse_document;

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parses_shamsiyya_definitions_and_partitions() {
        let src = r#"
كتاب: أم البراهين
المصنف: الإمام السنوسي
متن: العقيدة الصغرى
النص الأصلي: «الحكم العقلي ينحصر في ثلاثة أقسام»

حدّ: [واجب الوجود] هو ما ليس بـ[ممكن الوجود].
تقسيم (منفصلة حقيقية): كل [موجود] إما [واجب الوجود] وإما [ممكن الوجود].
"#;
        let doc = parse_document("test.mntq", src).expect("should parse");
        assert_eq!(doc.bibliography.kitab.as_deref(), Some("أم البراهين"));
        assert_eq!(doc.bibliography.original_texts.len(), 1);
        assert_eq!(doc.items.len(), 2);
        assert!(matches!(doc.items[0], Item::Definition { .. }));
        assert!(matches!(
            doc.items[1],
            Item::Partition {
                disj_kind: DisjunctionKind::Haqiqiyya,
                ..
            }
        ));
    }

    #[test]
    fn parses_modal_categoricals_relations_and_directives() {
        let src = r#"
ذات: [العالم] من [موجود].
مقدمة [إمكان العالم]: [العالم] [ممكن الوجود] بالإمكان الخاص.
مقدمة [افتقار الممكن]: كل [ممكن الوجود] [محتاج إلى] بعض [مرجّح] مغاير له بالضرورة.
قاعدة علاقة (لا انعكاس): [محتاج إلى].
قاعدة علاقة (تعدّي): [محتاج إلى].
دعوى [إثبات الواجب]: يوجد [واجب الوجود] بالضرورة.
تحقيق [إثبات الواجب].
منع [افتقار الممكن] عن [إثبات الواجب].
نقض [إثبات الواجب].
فحص الاتساق.
فحص المصادرة على [إثبات الواجب].
تقييد [افتقار الممكن] بـ: كل [ممكن الوجود] [محتاج إلى] بعض [واجب الوجود] بالضرورة.
"#;
        let doc = parse_document("modal.mntq", src).expect("should parse");
        assert_eq!(doc.items.len(), 12);
    }

    #[test]
    fn parses_conditionals_disjunctions_khulf_and_sabr() {
        let src = r#"
مقدمة [شرطية]: كلما كان الشيء [مركب] كان [محتاج إلى أجزائه] بالضرورة.
مقدمة [منفصلة]: منفصلة (مانعة جمع): إما ([العالم] [قديم] بالضرورة) وإما ([العالم] [حادث] بالضرورة).
فرض الخلف: [الواجب] [مركب] بالضرورة يلزم محال ([الواجب] [ممكن الوجود] بالضرورة) فبطل الفرض فتعين [الواجب] ليس [مركب] بالضرورة.
السبر والتقسيم: إما [العالم] [واجب الوجود] بالضرورة وإما [العالم] [ممكن الوجود] بالضرورة بطل [العالم] [واجب الوجود] بالضرورة فتعين [العالم] [ممكن الوجود] بالضرورة.
"#;
        let doc = parse_document("compound.mntq", src).expect("should parse");
        assert_eq!(doc.items.len(), 4);
        assert!(matches!(doc.items[2], Item::QiyasKhulf { .. }));
        assert!(matches!(doc.items[3], Item::SabrWaTaqsim { .. }));
    }

    #[test]
    fn parses_relational_implication_and_singular_relation() {
        let src = r#"
مقدمة [شمول الكلام للعلم]: كلما كان [الكلام الأزلي] [يخبر بـ] [مضمون] كان [صادق] بالضرورة.
مقدمة [ثبات الخبر]: [الكلام الأزلي] [يخبر بـ] [المضمون الكوني] بالضرورة.
دعوى [استحالة الكذب]: [الكلام الأزلي] لا [يخبر بـ] بعض [كاذب] بالضرورة.
"#;
        let doc = parse_document("kalam.mntq", src).expect("should parse");
        assert_eq!(doc.items.len(), 3);
        assert!(matches!(
            &doc.items[0],
            Item::Premise {
                formula: Formula::RelationalImplication { .. },
                ..
            }
        ));
        assert!(matches!(
            &doc.items[1],
            Item::Premise {
                formula: Formula::RelationalSingular { .. },
                ..
            }
        ));
    }

    #[test]
    fn rejects_unclosed_bracket_with_arabic_diagnostic() {
        let src = "كل [واجب الوجود [موجود].";
        let err = parse_document("bad.mntq", src).unwrap_err();
        let msg = format!("{err}");
        assert!(msg.contains("قوس مفهوم غير مغلق") || msg.contains("خطأ نحوي"));
    }
}
