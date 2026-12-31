use razi_ir::{EntityId, EntityRef, KripkeModule, ModalFormula, PredId, RelId, VarId};

/// Emit a `ModalFormula` in SMT-LIB2 evaluated at world variable/constant `world_expr`.
///
/// S5 alethic accessibility semantics (standard for Avicennan–Razi–Sanusi metaphysical necessity):
/// `□ φ` = `∀ w'. φ@w'`, `◇ φ` = `∃ w'. φ@w'`, `@w0 φ` = `φ@w0`.
/// Every world in `World` is accessible from every other world (equivalence class of `w0`).
pub fn emit_formula_smt(
    module: &KripkeModule,
    formula: &ModalFormula,
    world_expr: &str,
    world_counter: &mut usize,
) -> String {
    match formula {
        ModalFormula::True => "true".to_string(),
        ModalFormula::False => "false".to_string(),
        ModalFormula::Pred(pid, eref) => {
            let p = pred_smt(module, *pid);
            let e = eref_smt(module, eref);
            format!("({p} {world_expr} {e})")
        }
        ModalFormula::Rel(rid, a, b) => {
            let r = rel_smt(module, *rid);
            let ea = eref_smt(module, a);
            let eb = eref_smt(module, b);
            format!("({r} {world_expr} {ea} {eb})")
        }
        ModalFormula::Eq(a, b) => {
            format!("(= {} {})", eref_smt(module, a), eref_smt(module, b))
        }
        ModalFormula::Not(inner) => {
            format!(
                "(not {})",
                emit_formula_smt(module, inner, world_expr, world_counter)
            )
        }
        ModalFormula::And(fs) => {
            if fs.is_empty() {
                "true".to_string()
            } else if fs.len() == 1 {
                emit_formula_smt(module, &fs[0], world_expr, world_counter)
            } else {
                let parts: Vec<String> = fs
                    .iter()
                    .map(|f| emit_formula_smt(module, f, world_expr, world_counter))
                    .collect();
                format!("(and {})", parts.join(" "))
            }
        }
        ModalFormula::Or(fs) => {
            if fs.is_empty() {
                "false".to_string()
            } else if fs.len() == 1 {
                emit_formula_smt(module, &fs[0], world_expr, world_counter)
            } else {
                let parts: Vec<String> = fs
                    .iter()
                    .map(|f| emit_formula_smt(module, f, world_expr, world_counter))
                    .collect();
                format!("(or {})", parts.join(" "))
            }
        }
        ModalFormula::Implies(a, b) => {
            format!(
                "(=> {} {})",
                emit_formula_smt(module, a, world_expr, world_counter),
                emit_formula_smt(module, b, world_expr, world_counter)
            )
        }
        ModalFormula::Iff(a, b) => {
            format!(
                "(= {} {})",
                emit_formula_smt(module, a, world_expr, world_counter),
                emit_formula_smt(module, b, world_expr, world_counter)
            )
        }
        ModalFormula::Forall(v, body) => {
            let vname = var_smt(*v);
            format!(
                "(forall (({vname} Entity)) {})",
                emit_formula_smt(module, body, world_expr, world_counter)
            )
        }
        ModalFormula::Exists(v, body) => {
            let vname = var_smt(*v);
            format!(
                "(exists (({vname} Entity)) {})",
                emit_formula_smt(module, body, world_expr, world_counter)
            )
        }
        ModalFormula::Box(inner) | ModalFormula::Perpetual(inner) => {
            let wvar = format!("w_{}", *world_counter);
            *world_counter += 1;
            let body = emit_formula_smt(module, inner, &wvar, world_counter);
            format!("(forall (({wvar} World)) {body})")
        }
        ModalFormula::Diamond(inner) => {
            let wvar = format!("w_{}", *world_counter);
            *world_counter += 1;
            let body = emit_formula_smt(module, inner, &wvar, world_counter);
            format!("(exists (({wvar} World)) {body})")
        }
        ModalFormula::Actual(inner) => emit_formula_smt(module, inner, "w0", world_counter),
    }
}

fn pred_smt(module: &KripkeModule, pid: PredId) -> String {
    module
        .pred_by_id(pid)
        .map(|s| s.smt_name.clone())
        .unwrap_or_else(|| format!("P_{}", pid.0))
}

fn rel_smt(module: &KripkeModule, rid: RelId) -> String {
    module
        .rel_by_id(rid)
        .map(|s| s.smt_name.clone())
        .unwrap_or_else(|| format!("R_{}", rid.0))
}

fn entity_smt(module: &KripkeModule, eid: EntityId) -> String {
    module
        .entity_by_id(eid)
        .map(|s| s.smt_name.clone())
        .unwrap_or_else(|| format!("e_{}", eid.0))
}

fn var_smt(v: VarId) -> String {
    format!("x_{}", v.0)
}

fn eref_smt(module: &KripkeModule, eref: &EntityRef) -> String {
    match eref {
        EntityRef::Const(eid) => entity_smt(module, *eid),
        EntityRef::Var(v) => var_smt(*v),
    }
}

/// Emit unbounded SMT-LIB2 header declarations for general validity/unsat-core verification.
pub fn emit_unbounded_header(module: &KripkeModule, produce_cores: bool, is_z3: bool) -> String {
    let mut out = String::new();
    out.push_str("(set-logic ALL)\n");
    if produce_cores {
        out.push_str("(set-option :produce-unsat-cores true)\n");
        if is_z3 {
            out.push_str("(set-option :smt.core.minimize true)\n");
        }
    }
    out.push_str("(declare-sort World 0)\n");
    out.push_str("(declare-sort Entity 0)\n");
    out.push_str("(declare-const w0 World)\n");
    // Ensure Entity domain is non-empty (classical Aristotelian/Shamsiyya assumption)
    out.push_str("(declare-const e_default Entity)\n");

    for info in module.entities.values() {
        out.push_str(&format!(
            "; ذات: {}\n(declare-const {} Entity)\n",
            info.arabic_name, info.smt_name
        ));
    }
    for info in module.predicates.values() {
        out.push_str(&format!(
            "; مفهوم: {}\n(declare-fun {} (World Entity) Bool)\n",
            info.arabic_name, info.smt_name
        ));
    }
    for info in module.relations.values() {
        out.push_str(&format!(
            "; علاقة: {}\n(declare-fun {} (World Entity Entity) Bool)\n",
            info.arabic_name, info.smt_name
        ));
    }
    out
}

/// Emit bounded finite-domain SMT-LIB2 header with `num_worlds` worlds and `num_entities` domain elements.
pub fn emit_bounded_header(
    module: &KripkeModule,
    num_worlds: usize,
    num_entities: usize,
) -> String {
    let mut out = String::new();
    out.push_str("(set-logic ALL)\n");
    out.push_str("(set-option :produce-models true)\n");

    let world_ctors: Vec<String> = (0..num_worlds).map(|i| format!("(w{i})")).collect();
    out.push_str(&format!(
        "(declare-datatypes ((World 0)) (({})))\n",
        world_ctors.join(" ")
    ));

    let entity_ctors: Vec<String> = (0..num_entities).map(|i| format!("(d{i})")).collect();
    out.push_str(&format!(
        "(declare-datatypes ((Entity 0)) (({})))\n",
        entity_ctors.join(" ")
    ));

    for info in module.entities.values() {
        out.push_str(&format!(
            "; ذات: {}\n(declare-const {} Entity)\n",
            info.arabic_name, info.smt_name
        ));
    }
    for info in module.predicates.values() {
        out.push_str(&format!(
            "; مفهوم: {}\n(declare-fun {} (World Entity) Bool)\n",
            info.arabic_name, info.smt_name
        ));
    }
    for info in module.relations.values() {
        out.push_str(&format!(
            "; علاقة: {}\n(declare-fun {} (World Entity Entity) Bool)\n",
            info.arabic_name, info.smt_name
        ));
    }
    out
}

/// Build the `(get-value (...))` query terms to extract a complete finite Kripke model cleanly.
pub fn build_model_value_queries(
    module: &KripkeModule,
    num_worlds: usize,
    num_entities: usize,
) -> Vec<String> {
    let mut queries = Vec::new();
    for info in module.entities.values() {
        queries.push(info.smt_name.clone());
    }
    for info in module.predicates.values() {
        for w in 0..num_worlds {
            for d in 0..num_entities {
                queries.push(format!("({} w{w} d{d})", info.smt_name));
            }
        }
    }
    for info in module.relations.values() {
        for w in 0..num_worlds {
            for d1 in 0..num_entities {
                for d2 in 0..num_entities {
                    queries.push(format!("({} w{w} d{d1} d{d2})", info.smt_name));
                }
            }
        }
    }
    queries
}
