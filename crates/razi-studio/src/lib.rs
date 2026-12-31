use std::net::SocketAddr;
use std::path::PathBuf;
use std::sync::Arc;

use axum::extract::State;
use axum::http::{StatusCode, header};
use axum::response::{Html, IntoResponse, Response};
use axum::routing::{get, post};
use axum::{Json, Router};
use razi_ir::{DawrReport, analyze_dawr, lower_single_document};
use razi_lean::export_module_to_lean;
use razi_smt::{SmtEngine, SolverKind};
use razi_syntax::{normalize_arabic, parse_document};
use rust_embed::Embed;
use serde::{Deserialize, Serialize};

#[derive(Embed)]
#[folder = "assets/"]
struct StudioAssets;

#[derive(Clone)]
pub struct StudioState {
    pub workspace_root: PathBuf,
}

#[derive(Debug, Deserialize)]
struct AnalyzeRequest {
    source: String,
    #[serde(default)]
    action: String, // "check" | "itsaq" | "man" | "naqd" | "musadara" | "export-lean"
    #[serde(default)]
    premise: Option<String>,
    #[serde(default)]
    claim: Option<String>,
    #[serde(default)]
    dropped_premises: Vec<String>,
    #[serde(default)]
    solver: Option<String>,
}

#[derive(Debug, Serialize)]
struct AnalyzeResponse {
    ok: bool,
    error: Option<String>,
    dawr: Option<DawrReport>,
    assertions: Vec<AssertionSummary>,
    claims: Vec<ClaimSummary>,
    result: serde_json::Value,
}

#[derive(Debug, Serialize)]
struct AssertionSummary {
    id: String,
    canonical: String,
    arabic_label: String,
    kind: String,
    layer: String,
    kripke_preview: String,
}

#[derive(Debug, Serialize)]
struct ClaimSummary {
    id: String,
    canonical: String,
    arabic_label: String,
    kripke_preview: String,
}

#[derive(Debug, Serialize)]
struct PresetItem {
    id: String,
    title_ar: String,
    title_en: String,
    source: String,
}

pub fn build_router(workspace_root: PathBuf) -> Router {
    let state = Arc::new(StudioState { workspace_root });
    Router::new()
        .route("/", get(index_handler))
        .route("/api/presets", get(presets_handler))
        .route("/api/analyze", post(analyze_handler))
        .with_state(state)
}

pub async fn serve_studio(workspace_root: PathBuf, port: u16) -> Result<(), std::io::Error> {
    let app = build_router(workspace_root);
    let addr = SocketAddr::from(([127, 0, 0, 1], port));
    println!("razi-studio يعمل على: http://{addr}");
    println!("اضغط Ctrl+C للإيقاف.");
    let listener = tokio::net::TcpListener::bind(addr).await?;
    axum::serve(listener, app).await
}

async fn index_handler() -> Response {
    match StudioAssets::get("index.html") {
        Some(file) => {
            let html = String::from_utf8_lossy(file.data.as_ref()).to_string();
            (
                [(header::CONTENT_TYPE, "text/html; charset=utf-8")],
                Html(html),
            )
                .into_response()
        }
        None => (StatusCode::NOT_FOUND, "Studio index.html missing").into_response(),
    }
}

async fn presets_handler(State(state): State<Arc<StudioState>>) -> Json<Vec<PresetItem>> {
    let mut presets = Vec::new();
    let candidates = [
        (
            "sanusi_hashiya",
            "أم البراهين للسنوسي (المتن والشرح وحاشية الدسوقي)",
            "Al-Sanusi: Umm al-Barahin + Hashiya",
            "texts/sanusi_umm_al_barahin/matn.mntq",
        ),
        (
            "razi_totality",
            "المطالب العالية للرازي — مجموع الممكنات ومنع مبدأ التركيب",
            "Al-Razi: Totality of Contingents (Hume-Edwards)",
            "texts/razi_matalib/totality_of_contingents.mntq",
        ),
        (
            "razi_brute",
            "المطالب العالية — الهوية المجردة مقابل الترجيح بلا مرجح",
            "Al-Razi: Bare Identity vs. Brute Contingency",
            "texts/razi_matalib/bare_identity_vs_tarjih.mntq",
        ),
        (
            "razi_musawah",
            "المطالب العالية — قياس المساواة والسلسلة العلائقية (تعدّي)",
            "Al-Razi: Multi-Step Relational Qiyas al-Musawah",
            "texts/razi_matalib/qiyas_al_musawah_chain.mntq",
        ),
        (
            "shamsiyya_s4",
            "الرسالة الشمسية — الدائمة مقابل الضرورية (إطار S4)",
            "Al-Shamsiyya: Perpetual vs. Necessary (Frame S4)",
            "texts/razi_matalib/shamsiyya_daima_vs_daruriyya.mntq",
        ),
        (
            "falsafa_matn",
            "متن الفلاسفة (ابن سينا: الإشارات والشفاء) — العلية الموجبة وقاعدة الواحد والعلم بالجزئيات",
            "Falsafa Matn (Ibn Sina): Eternity, Ex Uno, Particulars",
            "texts/falsafa_ibn_sina/matn.mntq",
        ),
        (
            "kalam_kadhib",
            "الكلام الأزلي واستحالة الكذب — سند المنع من عالمين",
            "Eternal Kalam & Non-Deception (2-World Countermodel)",
            "texts/kalam_non_deception/istihalat_al_kadhib.mntq",
        ),
        (
            "kalam_musadara",
            "اختبار فحص المصادرة — كشف المصادرة على المطلوب",
            "Musadara Trap (Begging-the-Question Detector)",
            "texts/kalam_non_deception/musadara_trap.mntq",
        ),
    ];

    for (id, title_ar, title_en, rel_path) in candidates {
        let full = state.workspace_root.join(rel_path);
        if let Ok(source) = std::fs::read_to_string(&full) {
            presets.push(PresetItem {
                id: id.into(),
                title_ar: title_ar.into(),
                title_en: title_en.into(),
                source,
            });
        }
    }

    if presets.is_empty() {
        presets.push(PresetItem {
            id: "default".into(),
            title_ar: "مثال افتراضي: إثبات الواجب".into(),
            title_en: "Default: Contingent World -> Necessary Being".into(),
            source: "كتاب: مثال تمهيدي\nذات: [العالم] من [موجود].\nتقسيم (منفصلة حقيقية): كل [موجود] إما [واجب الوجود] وإما [ممكن الوجود].\nمقدمة [إمكان العالم]: [العالم] [ممكن الوجود] بالضرورة.\nمقدمة [انتهاء الممكن للواجب]: كل [ممكن الوجود] [محتاج إلى] بعض [واجب الوجود] بالضرورة.\nدعوى [إثبات الواجب]: يوجد [واجب الوجود] بالضرورة.\nتحقيق [إثبات الواجب].\n".into(),
        });
    }

    Json(presets)
}

async fn analyze_handler(Json(req): Json<AnalyzeRequest>) -> Json<AnalyzeResponse> {
    let doc = match parse_document("studio.mntq", &req.source) {
        Ok(d) => d,
        Err(err) => {
            return Json(AnalyzeResponse {
                ok: false,
                error: Some(format!("{err}")),
                dawr: None,
                assertions: Vec::new(),
                claims: Vec::new(),
                result: serde_json::json!({}),
            });
        }
    };

    let module = lower_single_document("studio", "studio.mntq", &doc);
    let dawr = analyze_dawr(&module);

    let assertions: Vec<AssertionSummary> = module
        .assertions
        .iter()
        .map(|a| AssertionSummary {
            id: a.id.clone(),
            canonical: a.canonical_label.clone(),
            arabic_label: a.arabic_label.clone(),
            kind: a.kind.arabic_name().to_string(),
            layer: a.layer.arabic_name().to_string(),
            kripke_preview: a.formula.pretty_kripke(&module),
        })
        .collect();

    let claims: Vec<ClaimSummary> = module
        .claims
        .iter()
        .map(|c| ClaimSummary {
            id: c.id.clone(),
            canonical: c.canonical_label.clone(),
            arabic_label: c.arabic_label.clone(),
            kripke_preview: c.formula.pretty_kripke(&module),
        })
        .collect();

    let solver = match req.solver.as_deref() {
        Some("cvc5") => SolverKind::Cvc5,
        _ => SolverKind::Z3,
    };
    let engine = SmtEngine::new(solver);

    let dropped_norm: Vec<String> = req
        .dropped_premises
        .iter()
        .map(|s| normalize_arabic(s))
        .collect();
    let dropped_refs: Vec<&str> = dropped_norm.iter().map(|s| s.as_str()).collect();

    let result = match req.action.as_str() {
        "itsaq" => match engine.check_consistency(&module, &dropped_refs, &[]) {
            Ok(rep) => serde_json::to_value(rep).unwrap_or_default(),
            Err(e) => {
                return Json(AnalyzeResponse {
                    ok: false,
                    error: Some(format!("{e}")),
                    dawr: Some(dawr),
                    assertions,
                    claims,
                    result: serde_json::json!({}),
                });
            }
        },
        "man" => {
            let prem_canon = req
                .premise
                .as_deref()
                .map(normalize_arabic)
                .or_else(|| module.assertions.last().map(|a| a.canonical_label.clone()))
                .unwrap_or_default();
            let claim_canon = req.claim.as_deref().map(normalize_arabic);
            match engine.run_man(&module, &prem_canon, claim_canon.as_deref()) {
                Ok(rep) => serde_json::to_value(rep).unwrap_or_default(),
                Err(e) => {
                    return Json(AnalyzeResponse {
                        ok: false,
                        error: Some(format!("{e}")),
                        dawr: Some(dawr),
                        assertions,
                        claims,
                        result: serde_json::json!({}),
                    });
                }
            }
        }
        "naqd" => {
            let claim_canon = req.claim.as_deref().map(normalize_arabic);
            match engine.run_naqd(&module, claim_canon.as_deref()) {
                Ok(rep) => serde_json::to_value(rep).unwrap_or_default(),
                Err(e) => {
                    return Json(AnalyzeResponse {
                        ok: false,
                        error: Some(format!("{e}")),
                        dawr: Some(dawr),
                        assertions,
                        claims,
                        result: serde_json::json!({}),
                    });
                }
            }
        }
        "export-lean" => match export_module_to_lean(&module, "Razi.Texts.Studio", &engine) {
            Ok(bundle) => serde_json::to_value(bundle).unwrap_or_default(),
            Err(e) => {
                return Json(AnalyzeResponse {
                    ok: false,
                    error: Some(format!("{e}")),
                    dawr: Some(dawr),
                    assertions,
                    claims,
                    result: serde_json::json!({}),
                });
            }
        },
        // "check" | "musadara" | default
        _ => {
            let consistency = engine.check_consistency(&module, &dropped_refs, &[]);
            let target_claim = req
                .claim
                .as_deref()
                .map(normalize_arabic)
                .and_then(|c| module.find_claim(&c))
                .or_else(|| module.claims.last());
            let validity = target_claim.map(|c| engine.verify_claim(&module, c, &dropped_refs, &[]));
            serde_json::json!({
                "consistency": consistency.ok(),
                "validity": validity.and_then(|r| r.ok()),
                "dropped_premises": req.dropped_premises,
            })
        }
    };

    Json(AnalyzeResponse {
        ok: true,
        error: None,
        dawr: Some(dawr),
        assertions,
        claims,
        result,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn embeds_studio_index_html() {
        let file = StudioAssets::get("index.html").expect("index.html must be embedded");
        let html = String::from_utf8_lossy(file.data.as_ref());
        assert!(html.contains("razi-lean"));
        assert!(html.contains("dir=\"rtl\""));
    }

    #[tokio::test]
    async fn studio_api_runs_check_and_man_live() {
        let src = r#"
ذات: [العالم] من [موجود].
مقدمة [إمكان العالم]: [العالم] [ممكن الوجود] بالضرورة.
مقدمة [افتقار الممكن]: كل [ممكن الوجود] [محتاج إلى] بعض [واجب الوجود] بالضرورة.
دعوى [إثبات الواجب]: يوجد [واجب الوجود] بالضرورة.
"#;
        let Json(resp) = analyze_handler(Json(AnalyzeRequest {
            source: src.into(),
            action: "man".into(),
            premise: Some("افتقار الممكن".into()),
            claim: Some("إثبات الواجب".into()),
            dropped_premises: vec![],
            solver: None,
        }))
        .await;
        assert!(resp.ok);
        assert_eq!(resp.result["premise_is_essential"], serde_json::json!(true));
        assert!(resp.result["countermodel_graph"]["worlds"].is_array());
    }
}
