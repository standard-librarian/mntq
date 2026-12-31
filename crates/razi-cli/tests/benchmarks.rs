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
}
