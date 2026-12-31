use std::collections::{BTreeMap, HashMap, HashSet};

use serde::{Deserialize, Serialize};

use crate::ir::{KripkeModule, TextLayer};

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum DawrKind {
    /// Circular definition (`دور في التعريف`)
    DefinitionalCycle,
    /// Circular premise/claim dependency (`دور في الاستدلال`)
    PremiseDependencyCycle,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct DawrCycle {
    pub kind: DawrKind,
    pub cycle: Vec<String>,
    pub arabic_message: String,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct DependencyNode {
    pub id: String,
    pub label: String,
    pub kind: String,
    pub layer: TextLayer,
    pub source_file: String,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct DependencyEdge {
    pub from: String,
    pub to: String,
    pub relation: String,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct DawrReport {
    pub has_dawr: bool,
    pub cycles: Vec<DawrCycle>,
    pub nodes: Vec<DependencyNode>,
    pub edges: Vec<DependencyEdge>,
}

/// Static Circularity (*Dawr*) DAG analyzer across *Umur 'Amma -> Matn -> Sharh -> Hashiya*.
pub fn analyze_dawr(module: &KripkeModule) -> DawrReport {
    let mut cycles = Vec::new();

    // 1. Check definitional graph (`A -> B` means definition of A uses concept B)
    let mut def_adj: BTreeMap<String, Vec<String>> = BTreeMap::new();
    for (def_c, used_c, _, _) in &module.definition_edges {
        def_adj
            .entry(def_c.clone())
            .or_default()
            .push(used_c.clone());
    }
    for cyc in find_cycles(&def_adj) {
        let trace = cyc.join(" ← ");
        cycles.push(DawrCycle {
            kind: DawrKind::DefinitionalCycle,
            arabic_message: format!("تحذير دور في التعريف (الدور المصرح/المضمر): {trace}"),
            cycle: cyc,
        });
    }

    // 2. Check explicit premise/claim dependency graph
    let mut prem_adj: BTreeMap<String, Vec<String>> = BTreeMap::new();
    let mut nodes = Vec::new();
    let mut edges = Vec::new();
    let mut label_map: HashMap<String, String> = HashMap::new();

    for a in &module.assertions {
        label_map.insert(a.canonical_label.clone(), a.arabic_label.clone());
        nodes.push(DependencyNode {
            id: a.canonical_label.clone(),
            label: a.arabic_label.clone(),
            kind: a.kind.arabic_name().to_string(),
            layer: a.layer,
            source_file: a.source_file.clone(),
        });
        for dep in &a.dependencies {
            prem_adj
                .entry(a.canonical_label.clone())
                .or_default()
                .push(dep.clone());
            edges.push(DependencyEdge {
                from: dep.clone(),
                to: a.canonical_label.clone(),
                relation: "بناء على".into(),
            });
        }
    }

    for c in &module.claims {
        label_map.insert(c.canonical_label.clone(), c.arabic_label.clone());
        nodes.push(DependencyNode {
            id: c.canonical_label.clone(),
            label: c.arabic_label.clone(),
            kind: "دعوى / مطلوب".into(),
            layer: c.layer,
            source_file: c.source_file.clone(),
        });
        if c.dependencies.is_empty() {
            // Link visible assertions to claims for the Matn -> Sharh -> Hashiya Dependency Atlas
            for a in &module.assertions {
                edges.push(DependencyEdge {
                    from: a.canonical_label.clone(),
                    to: c.canonical_label.clone(),
                    relation: "مقدمة".into(),
                });
            }
        } else {
            for dep in &c.dependencies {
                prem_adj
                    .entry(c.canonical_label.clone())
                    .or_default()
                    .push(dep.clone());
                edges.push(DependencyEdge {
                    from: dep.clone(),
                    to: c.canonical_label.clone(),
                    relation: "بناء على".into(),
                });
            }
        }
    }

    for cyc in find_cycles(&prem_adj) {
        let display_cyc: Vec<String> = cyc
            .iter()
            .map(|k| label_map.get(k).cloned().unwrap_or_else(|| k.clone()))
            .collect();
        let trace = display_cyc.join(" ← ");
        cycles.push(DawrCycle {
            kind: DawrKind::PremiseDependencyCycle,
            arabic_message: format!("تحذير دور في الاستدلال (توقف الشيء على نفسه): {trace}"),
            cycle: display_cyc,
        });
    }

    DawrReport {
        has_dawr: !cycles.is_empty(),
        cycles,
        nodes,
        edges,
    }
}

fn find_cycles(adj: &BTreeMap<String, Vec<String>>) -> Vec<Vec<String>> {
    let mut visited = HashSet::new();
    let mut on_stack = HashSet::new();
    let mut stack = Vec::new();
    let mut cycles = Vec::new();
    let mut seen_signatures = HashSet::new();

    for node in adj.keys() {
        if !visited.contains(node) {
            dfs(
                node,
                adj,
                &mut visited,
                &mut on_stack,
                &mut stack,
                &mut cycles,
                &mut seen_signatures,
            );
        }
    }
    cycles
}

fn dfs(
    node: &str,
    adj: &BTreeMap<String, Vec<String>>,
    visited: &mut HashSet<String>,
    on_stack: &mut HashSet<String>,
    stack: &mut Vec<String>,
    cycles: &mut Vec<Vec<String>>,
    seen_signatures: &mut HashSet<String>,
) {
    visited.insert(node.to_string());
    on_stack.insert(node.to_string());
    stack.push(node.to_string());

    if let Some(neighbors) = adj.get(node) {
        for next in neighbors {
            if !visited.contains(next) {
                dfs(
                    next,
                    adj,
                    visited,
                    on_stack,
                    stack,
                    cycles,
                    seen_signatures,
                );
            } else if on_stack.contains(next) {
                if let Some(pos) = stack.iter().position(|n| n == next) {
                    let mut cyc = stack[pos..].to_vec();
                    cyc.push(next.clone());
                    let sig = cyc.join("|");
                    if seen_signatures.insert(sig) {
                        cycles.push(cyc);
                    }
                }
            }
        }
    }

    stack.pop();
    on_stack.remove(node);
}
