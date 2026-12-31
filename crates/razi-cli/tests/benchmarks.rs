use std::path::Path;

use razi_ir::{analyze_dawr, load_and_lower_file};
use razi_smt::SmtEngine;
use razi_syntax::normalize_arabic;

#[test]
fn all_benchmarks_pass_dawr_and_consistency_gates() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap();
    let engine = SmtEngine::default();

    let files = [
        "texts/sanusi_umm_al_barahin/matn.mntq",
        "texts/sanusi_umm_al_barahin/sharh.mntq",
        "texts/sanusi_umm_al_barahin/hashiya.mntq",
        "texts/razi_matalib/totality_of_contingents.mntq",
        "texts/razi_matalib/cosmic_dimension_mukhassis.mntq",
        "texts/razi_matalib/bare_identity_vs_tarjih.mntq",
        "texts/razi_matalib/qiyas_al_musawah_chain.mntq",
        "texts/razi_matalib/shamsiyya_daima_vs_daruriyya.mntq",
        "texts/kalam_non_deception/istihalat_al_kadhib.mntq",
        "texts/kalam_non_deception/musadara_trap.mntq",
        "texts/falsafa_ibn_sina/matn.mntq",
        "texts/falsafa_ibn_sina/tahafut_critique.mntq",
        "texts/ghazali_iqtisad/raw_gaps.mntq",
        "texts/ghazali_iqtisad/sharh_repairs.mntq",
    ];

    for rel in files {
        let full = root.join(rel);
        let module = load_and_lower_file(&full).unwrap_or_else(|e| panic!("{rel}: {e}"));
        let dawr = analyze_dawr(&module);
        assert!(!dawr.has_dawr, "{rel} unexpectedly had Dawr cycles");
        let cons = engine
            .check_consistency(&module, &[], &[])
            .unwrap_or_else(|e| panic!("{rel}: {e}"));
        assert!(cons.consistent, "{rel} failed consistency gate: {}", cons.arabic_summary);
    }
}

#[test]
fn benchmark_countermodels_and_musadara_auto_discovered() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap();
    let engine = SmtEngine::default();

    // 1. Al-Razi Hume-Edwards countermodel
    let tot = load_and_lower_file(&root.join("texts/razi_matalib/totality_of_contingents.mntq")).unwrap();
    let man_he = engine.run_man(&tot, &normalize_arabic("مبدأ التركيب"), None).unwrap();
    assert!(man_he.premise_is_essential);
    assert!(man_he.countermodel.is_some());

    // 2. Al-Razi Bare Identity brute-contingent countermodel
    let brute = load_and_lower_file(&root.join("texts/razi_matalib/bare_identity_vs_tarjih.mntq")).unwrap();
    let naqd_brute = engine.run_naqd(&brute, None).unwrap();
    assert!(!naqd_brute.valid);
    assert!(naqd_brute.countermodel.as_ref().unwrap().num_worlds >= 2);

    // 3. Eternal Kalam 2-world lie-relation countermodel
    let kalam = load_and_lower_file(&root.join("texts/kalam_non_deception/istihalat_al_kadhib.mntq")).unwrap();
    let man_kalam = engine
        .run_man(&kalam, &normalize_arabic("شمول الكلام للعلم"), None)
        .unwrap();
    assert!(man_kalam.premise_is_essential);
    assert!(man_kalam.countermodel.as_ref().unwrap().num_worlds >= 2);

    // 4. Musadara trap caught
    let mus = load_and_lower_file(&root.join("texts/kalam_non_deception/musadara_trap.mntq")).unwrap();
    let val_mus = engine.verify_claim(&mus, &mus.claims[0], &[], &[]).unwrap();
    assert!(val_mus.valid);
    assert!(val_mus.musadara_warning.is_some());

    // 5. Falsafa Matn accepted -> 3 Tahafut/Razi flaws exposed via Man + Musadara
    let fal = load_and_lower_file(&root.join("texts/falsafa_ibn_sina/tahafut_critique.mntq")).unwrap();
    let man_qidam = engine
        .run_man(
            &fal,
            &normalize_arabic("العلية الموجبة بالذات"),
            Some(&normalize_arabic("قدم العالم")),
        )
        .unwrap();
    assert!(man_qidam.premise_is_essential);
    assert!(man_qidam.countermodel.is_some());

    let man_wahid = engine
        .run_man(
            &fal,
            &normalize_arabic("قاعدة الواحد"),
            Some(&normalize_arabic("انحصار الصدور في الواحد")),
        )
        .unwrap();
    assert!(man_wahid.premise_is_essential);
    assert!(man_wahid.countermodel.is_some());

    let man_juz = engine
        .run_man(
            &fal,
            &normalize_arabic("تغير العلم بتغير المعلوم"),
            Some(&normalize_arabic("نفي العلم بالجزئي المتغير")),
        )
        .unwrap();
    assert!(man_juz.premise_is_essential);
    assert!(
        man_juz.countermodel.as_ref().unwrap().num_worlds >= 2,
        "eclipse changing across worlds requires ≥ 2 worlds"
    );

    // 6. Verbatim Imam al-Sanusi Umm al-Barahin Hashiya objections:
    //    (a) Dropping `ملازم الحادث حادث` refutes `حدوث العالم`
    //    (b) Dropping `امتناع الدور والتسلسل` yields a Dawr cycle countermodel against `قدم المحدث ووجوبه`
    //    (c) Dropping `تعدد الواجب يقتضي إمكان التمانع` yields a 2-deity Tawafuq countermodel against `الوحدانية`
    let sanusi = load_and_lower_file(&root.join("texts/sanusi_umm_al_barahin/hashiya.mntq")).unwrap();
    let man_mulazim = engine
        .run_man(
            &sanusi,
            &normalize_arabic("ملازم الحادث حادث"),
            Some(&normalize_arabic("حدوث العالم")),
        )
        .unwrap();
    assert!(man_mulazim.premise_is_essential);
    assert!(man_mulazim.countermodel.is_some());

    let man_dawr = engine
        .run_man(
            &sanusi,
            &normalize_arabic("امتناع الدور والتسلسل"),
            Some(&normalize_arabic("قدم المحدث ووجوبه")),
        )
        .unwrap();
    assert!(man_dawr.premise_is_essential);
    assert!(man_dawr.countermodel.is_some());

    let man_tamanu = engine
        .run_man(
            &sanusi,
            &normalize_arabic("تعدد الواجب يقتضي إمكان التمانع"),
            Some(&normalize_arabic("الوحدانية")),
        )
        .unwrap();
    assert!(man_tamanu.premise_is_essential);
    assert!(man_tamanu.countermodel.is_some());

    // 7. Imam al-Ghazali al-Iqtisad fi al-I'tiqad (Qutb 1, Da'was 1-4):
    //    Raw literal formalization exposes 4 countermodels via Naqd (incl. 2-world persistence cascade on Da'wa 3 & 4),
    //    and sharh_repairs closes them with minimal suppressed premises proven essential via Man.
    let iqtisad_raw = load_and_lower_file(&root.join("texts/ghazali_iqtisad/raw_gaps.mntq")).unwrap();
    let naqd_d3 = engine
        .run_naqd(&iqtisad_raw, Some(&normalize_arabic("الدعوى ٣: استحالة عدم القديم")))
        .unwrap();
    assert!(!naqd_d3.valid);
    assert!(naqd_d3.countermodel.as_ref().unwrap().num_worlds >= 2);

    let naqd_d4 = engine
        .run_naqd(&iqtisad_raw, Some(&normalize_arabic("الدعوى ٤: تنزه القديم عن التحيز")))
        .unwrap();
    assert!(!naqd_d4.valid);
    assert!(naqd_d4.countermodel.as_ref().unwrap().num_worlds >= 2);

    let iqtisad_rep = load_and_lower_file(&root.join("texts/ghazali_iqtisad/sharh_repairs.mntq")).unwrap();
    let man_baqa = engine
        .run_man(
            &iqtisad_rep,
            &normalize_arabic("ما ثبت قدمه استحال عدمه"),
            Some(&normalize_arabic("الدعوى ٤: تنزه القديم عن التحيز")),
        )
        .unwrap();
    assert!(man_baqa.premise_is_essential);
    assert!(man_baqa.countermodel.as_ref().unwrap().num_worlds >= 2);
}

#[test]
fn falsafa_fayd_strict_contradiction_caught_by_itsaq() {
    // Accepting strict Emanation (Fayd) where simplicity is preserved through emanation
    // AND accepting the observed plural cosmos yields a hidden contradiction caught by `فحص الاتساق`!
    let src = r#"
ذات: [العقل الأول].
ذات: [العالم المتكثر].
مقدمة [بساطة الصادر الأول]: [العقل الأول] [بسيط] بالضرورة.
مقدمة [قاعدة الواحد المشددة]: كلما كان الشيء [صادر عن بسيط] كان [بسيط] بالضرورة.
مقدمة [صدور العالم عن العقل الأول]: [العالم المتكثر] [صادر عن بسيط] بالضرورة.
مقدمة [تكثر العالم المشاهد]: [العالم المتكثر] [متكثر] بالضرورة.
مقدمة [تباين البسيط والمتكثر]: لا شيء من [بسيط] [متكثر] بالضرورة.
"#;
    let doc = razi_syntax::parse_document("fayd_contradiction.mntq", src).unwrap();
    let module = razi_ir::lower_single_document("fayd", "fayd_contradiction.mntq", &doc);
    let engine = SmtEngine::default();
    let cons = engine.check_consistency(&module, &[], &[]).unwrap();
    assert!(
        !cons.consistent,
        "strict Fayd + observed plurality must fail Consistency Gate!"
    );
    assert!(cons.conflicting_premises.len() >= 3);
}
