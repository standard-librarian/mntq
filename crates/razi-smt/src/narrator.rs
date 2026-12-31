use razi_ir::KripkeModule;
use serde::{Deserialize, Serialize};

use crate::model::FiniteKripkeModel;

/// Structured JSON representation for Alloy-style SVG Kripke visualization in `razi-studio`.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct AlloyKripkeGraph {
    pub title_arabic: String,
    pub frame: String,
    pub narrative_arabic: String,
    pub worlds: Vec<AlloyWorld>,
    pub accessibility_edges: Vec<(String, String)>,
    pub temporal_edges: Vec<(String, String)>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct AlloyWorld {
    pub id: String,
    pub arabic_label: String,
    pub is_actual: bool,
    pub entities: Vec<AlloyEntityState>,
    pub relations: Vec<AlloyRelationEdge>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct AlloyEntityState {
    pub domain_id: String,
    pub display_name: String,
    pub bound_names: Vec<String>,
    pub true_predicates: Vec<String>,
    pub false_predicates: Vec<String>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct AlloyRelationEdge {
    pub from_id: String,
    pub from_name: String,
    pub to_id: String,
    pub to_name: String,
    pub relation_arabic: String,
}

/// Translates a finite Kripke model into classical Arabic *Kalam* prose AND structured Alloy-style graph JSON.
pub fn narrate_model_arabic(
    module: &KripkeModule,
    model: &FiniteKripkeModel,
    title_arabic: &str,
) -> AlloyKripkeGraph {
    let mut domain_names: Vec<Vec<String>> = vec![Vec::new(); model.num_entities];
    for info in module.entities.values() {
        if let Some(&d_idx) = model.entity_assignments.get(&info.smt_name) {
            if d_idx < model.num_entities {
                domain_names[d_idx].push(info.arabic_name.clone());
            }
        }
    }

    let domain_display = |d: usize| -> String {
        if domain_names[d].is_empty() {
            format!("ذات_{}", to_arabic_numeral(d + 1))
        } else {
            domain_names[d].join(" = ")
        }
    };

    let mut worlds = Vec::new();
    let mut prose_lines = Vec::new();

    prose_lines.push(format!(
        "{title_arabic} — نموذج كريبكي منتهٍ ({} عالم/عوالم، {} ذات/ذوات):",
        to_arabic_numeral(model.num_worlds),
        to_arabic_numeral(model.num_entities)
    ));

    for w in 0..model.num_worlds {
        let w_id = format!("w{w}");
        let w_label = if w == 0 {
            "العالم الفعلي (ع٠)".to_string()
        } else {
            format!("العالم الممكن {} (ع{})", to_arabic_numeral(w + 1), to_arabic_numeral(w))
        };

        let mut entity_states = Vec::new();
        let mut world_clauses = Vec::new();

        for (d, bound) in domain_names.iter().enumerate().take(model.num_entities) {
            let mut true_preds = Vec::new();
            let mut false_preds = Vec::new();
            for info in module.predicates.values() {
                if let Some(tbl) = model.predicates.get(&info.smt_name) {
                    if tbl.get(w).and_then(|row| row.get(d)).copied().unwrap_or(false) {
                        true_preds.push(info.arabic_name.clone());
                    } else {
                        false_preds.push(info.arabic_name.clone());
                    }
                }
            }
            let dname = domain_display(d);
            if !true_preds.is_empty() {
                let preds_str = true_preds
                    .iter()
                    .map(|p| format!("[{p}]"))
                    .collect::<Vec<_>>()
                    .join("، و");
                world_clauses.push(format!("الذات ({dname}) متصفة بـ: {preds_str}"));
            } else {
                world_clauses.push(format!("الذات ({dname}) لا تتصف بأي صفة موجبة في هذا العالم"));
            }

            entity_states.push(AlloyEntityState {
                domain_id: format!("d{d}"),
                display_name: dname,
                bound_names: bound.clone(),
                true_predicates: true_preds,
                false_predicates: false_preds,
            });
        }

        let mut rel_edges = Vec::new();
        for info in module.relations.values() {
            if let Some(tbl) = model.relations.get(&info.smt_name) {
                for d1 in 0..model.num_entities {
                    for d2 in 0..model.num_entities {
                        if tbl
                            .get(w)
                            .and_then(|r1| r1.get(d1))
                            .and_then(|r2| r2.get(d2))
                            .copied()
                            .unwrap_or(false)
                        {
                            let n1 = domain_display(d1);
                            let n2 = domain_display(d2);
                            world_clauses.push(format!(
                                "تتحقق النسبة: ({n1}) [{}] ({n2})",
                                info.arabic_name
                            ));
                            rel_edges.push(AlloyRelationEdge {
                                from_id: format!("d{d1}"),
                                from_name: n1,
                                to_id: format!("d{d2}"),
                                to_name: n2,
                                relation_arabic: info.arabic_name.clone(),
                            });
                        }
                    }
                }
            }
        }

        prose_lines.push(format!("• في {w_label}: {}.", world_clauses.join("؛ ")));

        worlds.push(AlloyWorld {
            id: w_id,
            arabic_label: w_label,
            is_actual: w == 0,
            entities: entity_states,
            relations: rel_edges,
        });
    }

    // Real alethic `acc` and temporal `temp` accessibility edges from the solver model
    let mut accessibility_edges = Vec::new();
    let mut temporal_edges = Vec::new();
    for w1 in 0..model.num_worlds {
        for w2 in 0..model.num_worlds {
            if model
                .acc
                .get(w1)
                .and_then(|r| r.get(w2))
                .copied()
                .unwrap_or(false)
            {
                accessibility_edges.push((format!("w{w1}"), format!("w{w2}")));
            }
            if model
                .temp
                .get(w1)
                .and_then(|r| r.get(w2))
                .copied()
                .unwrap_or(false)
            {
                temporal_edges.push((format!("w{w1}"), format!("w{w2}")));
            }
        }
    }

    AlloyKripkeGraph {
        title_arabic: title_arabic.to_string(),
        frame: module.frame.as_str().to_string(),
        narrative_arabic: prose_lines.join("\n"),
        worlds,
        accessibility_edges,
        temporal_edges,
    }
}

pub fn to_arabic_numeral(n: usize) -> String {
    n.to_string()
        .chars()
        .map(|c| match c {
            '0' => '٠',
            '1' => '١',
            '2' => '٢',
            '3' => '٣',
            '4' => '٤',
            '5' => '٥',
            '6' => '٦',
            '7' => '٧',
            '8' => '٨',
            '9' => '٩',
            other => other,
        })
        .collect()
}
