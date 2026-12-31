use std::collections::{HashMap, HashSet};
use std::path::{Path, PathBuf};

use indexmap::IndexMap;
use razi_syntax::{
    Bibliography, ConceptExpr, DirectiveKind, DisjunctionKind, Document, Formula, FrameKind, Item,
    Modality, Quantifier, RelQuantifier, RelationProperty, Span, Term, normalize_arabic,
    parse_document,
};
use thiserror::Error;

use crate::ir::*;

#[derive(Debug, Error)]
pub enum LowerError {
    #[error("تعذّر قراءة ملف المنطق المستورد '{path}': {source}")]
    Io {
        path: String,
        #[source]
        source: std::io::Error,
    },
    #[error(transparent)]
    Syntax(#[from] razi_syntax::SyntaxError),
    #[error("دور في استيراد الملفات (استيراد دائري): {chain}")]
    CircularImport { chain: String },
}

pub fn infer_layer(bib: &Bibliography, file_name: &str) -> TextLayer {
    if bib.hashiya.is_some() || file_name.contains("hashiya") {
        TextLayer::Hashiya
    } else if bib.sharh.is_some() || file_name.contains("sharh") {
        TextLayer::Sharh
    } else if file_name.contains("umur") {
        TextLayer::UmurAmma
    } else {
        TextLayer::Matn
    }
}

/// Lower a single already-parsed document into a `KripkeModule`.
pub fn lower_single_document(name: &str, file_name: &str, doc: &Document) -> KripkeModule {
    let mut ctx = LowerCtx::new(name.to_string());
    let layer = infer_layer(&doc.bibliography, file_name);
    ctx.merge_bibliography(&doc.bibliography);
    ctx.source_files.push(file_name.to_string());
    ctx.lower_doc(file_name, layer, doc);
    ctx.finish()
}

/// Load and lower a `.mntq` file along with all transitive `استيراد:` files (Matn -> Sharh -> Hashiya).
pub fn load_and_lower_file(path: &Path) -> Result<KripkeModule, LowerError> {
    let canonical_root = std::fs::canonicalize(path).unwrap_or_else(|_| path.to_path_buf());
    let module_name = path
        .file_stem()
        .and_then(|s| s.to_str())
        .unwrap_or("module")
        .to_string();

    let mut visited = HashSet::new();
    let mut active_stack = Vec::new();
    let mut ordered_docs: Vec<(String, TextLayer, Document)> = Vec::new();

    load_recursive(
        &canonical_root,
        &mut visited,
        &mut active_stack,
        &mut ordered_docs,
    )?;

    let mut ctx = LowerCtx::new(module_name);
    for (file_name, layer, doc) in &ordered_docs {
        ctx.merge_bibliography(&doc.bibliography);
        ctx.source_files.push(file_name.clone());
        ctx.lower_doc(file_name, *layer, doc);
    }

    Ok(ctx.finish())
}

fn load_recursive(
    path: &Path,
    visited: &mut HashSet<PathBuf>,
    active_stack: &mut Vec<PathBuf>,
    ordered_docs: &mut Vec<(String, TextLayer, Document)>,
) -> Result<(), LowerError> {
    let canon = std::fs::canonicalize(path).unwrap_or_else(|_| path.to_path_buf());
    if active_stack.contains(&canon) {
        let chain = active_stack
            .iter()
            .chain(std::iter::once(&canon))
            .map(|p| {
                p.file_name()
                    .and_then(|s| s.to_str())
                    .unwrap_or("?")
                    .to_string()
            })
            .collect::<Vec<_>>()
            .join(" ← ");
        return Err(LowerError::CircularImport { chain });
    }
    if visited.contains(&canon) {
        return Ok(());
    }
    active_stack.push(canon.clone());

    let src = std::fs::read_to_string(&canon).map_err(|source| LowerError::Io {
        path: canon.display().to_string(),
        source,
    })?;
    let file_display = canon
        .file_name()
        .and_then(|s| s.to_str())
        .unwrap_or("source.mntq")
        .to_string();
    let doc = parse_document(&file_display, &src)?;

    let parent_dir = canon.parent().unwrap_or_else(|| Path::new("."));
    for imp in &doc.imports {
        let imp_path = parent_dir.join(&imp.path);
        load_recursive(&imp_path, visited, active_stack, ordered_docs)?;
    }

    active_stack.pop();
    visited.insert(canon);
    let layer = infer_layer(&doc.bibliography, &file_display);
    ordered_docs.push((file_display, layer, doc));
    Ok(())
}

struct LowerCtx {
    name: String,
    bibliography: Bibliography,
    source_files: Vec<String>,
    entities: IndexMap<String, SymbolInfo>,
    predicates: IndexMap<String, SymbolInfo>,
    relations: IndexMap<String, SymbolInfo>,
    assertions: Vec<NamedAssertion>,
    claims: Vec<NamedClaim>,
    directives: Vec<LoweredDirective>,
    raw_directives: Vec<DirectiveKind>,
    definition_edges: Vec<(String, String, String, Span)>,
    next_var: usize,
    label_counts: HashMap<String, usize>,
}

impl LowerCtx {
    fn new(name: String) -> Self {
        Self {
            name,
            bibliography: Bibliography::default(),
            source_files: Vec::new(),
            entities: IndexMap::new(),
            predicates: IndexMap::new(),
            relations: IndexMap::new(),
            assertions: Vec::new(),
            claims: Vec::new(),
            directives: Vec::new(),
            raw_directives: Vec::new(),
            definition_edges: Vec::new(),
            next_var: 0,
            label_counts: HashMap::new(),
        }
    }

    fn merge_bibliography(&mut self, bib: &Bibliography) {
        if bib.kitab.is_some() {
            self.bibliography.kitab = bib.kitab.clone();
        }
        if bib.musannif.is_some() {
            self.bibliography.musannif = bib.musannif.clone();
        }
        if bib.matn.is_some() {
            self.bibliography.matn = bib.matn.clone();
        }
        if bib.sharh.is_some() {
            self.bibliography.sharh = bib.sharh.clone();
        }
        if bib.hashiya.is_some() {
            self.bibliography.hashiya = bib.hashiya.clone();
        }
        if bib.frame.is_some() {
            self.bibliography.frame = bib.frame;
        }
        self.bibliography
            .original_texts
            .extend(bib.original_texts.clone());
    }

    fn fresh_var(&mut self) -> VarId {
        let v = VarId(self.next_var);
        self.next_var += 1;
        v
    }

    fn intern_entity(&mut self, term: &Term) -> EntityId {
        if let Some(info) = self.entities.get(&term.canonical) {
            return EntityId(info.id);
        }
        let id = self.entities.len();
        self.entities.insert(
            term.canonical.clone(),
            SymbolInfo {
                id,
                canonical: term.canonical.clone(),
                arabic_name: term.raw.clone(),
                smt_name: format!("e_{id}"),
                lean_name: format!("e_{id}"),
            },
        );
        EntityId(id)
    }

    fn intern_pred(&mut self, term: &Term) -> PredId {
        if let Some(info) = self.predicates.get(&term.canonical) {
            return PredId(info.id);
        }
        let id = self.predicates.len();
        self.predicates.insert(
            term.canonical.clone(),
            SymbolInfo {
                id,
                canonical: term.canonical.clone(),
                arabic_name: term.raw.clone(),
                smt_name: format!("P_{id}"),
                lean_name: format!("P_{id}"),
            },
        );
        PredId(id)
    }

    fn intern_rel(&mut self, term: &Term) -> RelId {
        if let Some(info) = self.relations.get(&term.canonical) {
            return RelId(info.id);
        }
        let id = self.relations.len();
        self.relations.insert(
            term.canonical.clone(),
            SymbolInfo {
                id,
                canonical: term.canonical.clone(),
                arabic_name: term.raw.clone(),
                smt_name: format!("R_{id}"),
                lean_name: format!("R_{id}"),
            },
        );
        RelId(id)
    }

    fn next_unique_smt_label(&mut self, prefix: &str) -> String {
        let count = self.label_counts.entry(prefix.to_string()).or_insert(0);
        let idx = *count;
        *count += 1;
        format!("{prefix}_{idx}")
    }

    fn lower_doc(&mut self, file_name: &str, layer: TextLayer, doc: &Document) {
        // First pass: register explicitly declared entities so references resolve deterministically.
        for item in &doc.items {
            if let Item::EntityDecl { entity, kind, span } = item {
                let eid = self.intern_entity(entity);
                if let Some(k) = kind {
                    let pid = self.intern_pred(k);
                    let smt_label = self.next_unique_smt_label("p_decl");
                    let arabic_label = format!("تصريح ذات: {} من {}", entity.raw, k.raw);
                    self.assertions.push(NamedAssertion {
                        id: smt_label.clone(),
                        canonical_label: normalize_arabic(&arabic_label),
                        arabic_label,
                        smt_label,
                        kind: AssertionKind::Premise,
                        layer,
                        source_file: file_name.to_string(),
                        formula: ModalFormula::Box(Box::new(ModalFormula::Pred(
                            pid,
                            EntityRef::Const(eid),
                        ))),
                        dependencies: Vec::new(),
                        span: *span,
                    });
                }
            }
        }

        // Second pass: lower all items.
        for item in &doc.items {
            match item {
                Item::Masalah { .. } | Item::EntityDecl { .. } => {}
                Item::Definition {
                    label,
                    definiendum,
                    definiens,
                    span,
                } => {
                    let def_pid = self.intern_pred(definiendum);
                    let x = self.fresh_var();
                    // Collect definitional concept dependencies for *Dawr* analysis
                    let mut used_concepts = Vec::new();
                    collect_concept_atoms(definiens, &mut used_concepts);
                    for used in used_concepts {
                        self.definition_edges.push((
                            definiendum.canonical.clone(),
                            used,
                            file_name.to_string(),
                            *span,
                        ));
                    }
                    let rhs = self.lower_concept(definiens, EntityRef::Var(x));
                    let formula = ModalFormula::Box(Box::new(ModalFormula::Forall(
                        x,
                        Box::new(ModalFormula::Iff(
                            Box::new(ModalFormula::Pred(def_pid, EntityRef::Var(x))),
                            Box::new(rhs),
                        )),
                    )));
                    let arabic_label = label
                        .as_ref()
                        .map(|t| t.raw.clone())
                        .unwrap_or_else(|| format!("حدّ {}", definiendum.raw));
                    let canonical_label = label
                        .as_ref()
                        .map(|t| t.canonical.clone())
                        .unwrap_or_else(|| normalize_arabic(&arabic_label));
                    let smt_label = self.next_unique_smt_label("p_def");
                    self.assertions.push(NamedAssertion {
                        id: smt_label.clone(),
                        canonical_label,
                        arabic_label,
                        smt_label,
                        kind: AssertionKind::Definition,
                        layer,
                        source_file: file_name.to_string(),
                        formula,
                        dependencies: Vec::new(),
                        span: *span,
                    });
                }
                Item::Partition {
                    label,
                    disj_kind,
                    domain,
                    branches,
                    modality,
                    span,
                } => {
                    let dom_pid = self.intern_pred(domain);
                    let branch_pids: Vec<PredId> =
                        branches.iter().map(|b| self.intern_pred(b)).collect();
                    let x = self.fresh_var();
                    let branch_atoms: Vec<ModalFormula> = branch_pids
                        .iter()
                        .map(|p| ModalFormula::Pred(*p, EntityRef::Var(x)))
                        .collect();
                    let disj_body = build_disjunction_formula(*disj_kind, branch_atoms);
                    let core = ModalFormula::Forall(
                        x,
                        Box::new(ModalFormula::Implies(
                            Box::new(ModalFormula::Pred(dom_pid, EntityRef::Var(x))),
                            Box::new(disj_body),
                        )),
                    );
                    let formula = core.wrap_modality(*modality);
                    let arabic_label = label
                        .as_ref()
                        .map(|t| t.raw.clone())
                        .unwrap_or_else(|| format!("تقسيم {}", domain.raw));
                    let canonical_label = label
                        .as_ref()
                        .map(|t| t.canonical.clone())
                        .unwrap_or_else(|| normalize_arabic(&arabic_label));
                    let smt_label = self.next_unique_smt_label("p_part");
                    self.assertions.push(NamedAssertion {
                        id: smt_label.clone(),
                        canonical_label,
                        arabic_label,
                        smt_label,
                        kind: AssertionKind::Partition,
                        layer,
                        source_file: file_name.to_string(),
                        formula,
                        dependencies: Vec::new(),
                        span: *span,
                    });
                }
                Item::RelationRule {
                    label,
                    property,
                    relation,
                    target_relation,
                    span,
                } => {
                    let rid = self.intern_rel(relation);
                    let target_rid = target_relation.as_ref().map(|t| self.intern_rel(t));
                    let formula = self.lower_relation_rule(*property, rid, target_rid);
                    let arabic_label = label
                        .as_ref()
                        .map(|t| t.raw.clone())
                        .unwrap_or_else(|| format!("قاعدة علاقة {}", relation.raw));
                    let canonical_label = label
                        .as_ref()
                        .map(|t| t.canonical.clone())
                        .unwrap_or_else(|| normalize_arabic(&arabic_label));
                    let smt_label = self.next_unique_smt_label("p_rel");
                    self.assertions.push(NamedAssertion {
                        id: smt_label.clone(),
                        canonical_label,
                        arabic_label,
                        smt_label,
                        kind: AssertionKind::RelationRule,
                        layer,
                        source_file: file_name.to_string(),
                        formula,
                        dependencies: Vec::new(),
                        span: *span,
                    });
                }
                Item::Premise {
                    label,
                    formula,
                    dependencies,
                    span,
                } => {
                    let lowered = self.lower_formula(formula);
                    let smt_label = self.next_unique_smt_label("p_prem");
                    self.assertions.push(NamedAssertion {
                        id: smt_label.clone(),
                        canonical_label: label.canonical.clone(),
                        arabic_label: label.raw.clone(),
                        smt_label,
                        kind: AssertionKind::Premise,
                        layer,
                        source_file: file_name.to_string(),
                        formula: lowered,
                        dependencies: dependencies.iter().map(|d| d.canonical.clone()).collect(),
                        span: *span,
                    });
                }
                Item::Claim {
                    label,
                    formula,
                    dependencies,
                    span,
                } => {
                    let lowered = self.lower_formula(formula);
                    let lean_name = format!("claim_{}", self.claims.len());
                    let id = format!("c_{}", self.claims.len());
                    self.claims.push(NamedClaim {
                        id,
                        canonical_label: label.canonical.clone(),
                        arabic_label: label.raw.clone(),
                        lean_name,
                        layer,
                        source_file: file_name.to_string(),
                        formula: lowered,
                        dependencies: dependencies.iter().map(|d| d.canonical.clone()).collect(),
                        span: *span,
                    });
                }
                Item::QiyasKhulf {
                    label,
                    assumption,
                    absurdity,
                    conclusion,
                    span,
                } => {
                    // Sound reductio bridge: (assumption -> absurdity) ∧ ¬absurdity -> conclusion
                    // Recorded as a claim to verify that `conclusion` follows!
                    let _a = self.lower_formula(assumption);
                    let _abs = self.lower_formula(absurdity);
                    let conc = self.lower_formula(conclusion);
                    let arabic_label = label
                        .as_ref()
                        .map(|t| t.raw.clone())
                        .unwrap_or_else(|| format!("قياس الخلف {}", self.claims.len() + 1));
                    let canonical_label = label
                        .as_ref()
                        .map(|t| t.canonical.clone())
                        .unwrap_or_else(|| normalize_arabic(&arabic_label));
                    let lean_name = format!("claim_{}", self.claims.len());
                    let id = format!("c_{}", self.claims.len());
                    self.claims.push(NamedClaim {
                        id,
                        canonical_label,
                        arabic_label,
                        lean_name,
                        layer,
                        source_file: file_name.to_string(),
                        formula: conc,
                        dependencies: Vec::new(),
                        span: *span,
                    });
                }
                Item::SabrWaTaqsim {
                    label,
                    alternatives,
                    refuted,
                    remaining,
                    span,
                } => {
                    // Emit disjunctive alternatives & refuted branches as premises, and remaining as claim!
                    if !alternatives.is_empty() {
                        let alts: Vec<ModalFormula> = alternatives
                            .iter()
                            .map(|f| self.lower_formula(f))
                            .collect();
                        let smt_label = self.next_unique_smt_label("p_sabr_alt");
                        let arabic_label = label
                            .as_ref()
                            .map(|t| format!("حصر {}", t.raw))
                            .unwrap_or_else(|| "حصر السبر والتقسيم".into());
                        self.assertions.push(NamedAssertion {
                            id: smt_label.clone(),
                            canonical_label: normalize_arabic(&arabic_label),
                            arabic_label,
                            smt_label,
                            kind: AssertionKind::SabrWaTaqsim,
                            layer,
                            source_file: file_name.to_string(),
                            formula: ModalFormula::Or(alts),
                            dependencies: Vec::new(),
                            span: *span,
                        });
                    }
                    for (i, r) in refuted.iter().enumerate() {
                        let rf = self.lower_formula(r);
                        let smt_label = self.next_unique_smt_label("p_sabr_ref");
                        let arabic_label = format!("إبطال القسم {}", i + 1);
                        self.assertions.push(NamedAssertion {
                            id: smt_label.clone(),
                            canonical_label: normalize_arabic(&arabic_label),
                            arabic_label,
                            smt_label,
                            kind: AssertionKind::SabrWaTaqsim,
                            layer,
                            source_file: file_name.to_string(),
                            formula: ModalFormula::Not(Box::new(rf)),
                            dependencies: Vec::new(),
                            span: *span,
                        });
                    }
                    let rem = self.lower_formula(remaining);
                    let arabic_label = label
                        .as_ref()
                        .map(|t| t.raw.clone())
                        .unwrap_or_else(|| format!("نتيجة السبر {}", self.claims.len() + 1));
                    let canonical_label = label
                        .as_ref()
                        .map(|t| t.canonical.clone())
                        .unwrap_or_else(|| normalize_arabic(&arabic_label));
                    let lean_name = format!("claim_{}", self.claims.len());
                    let id = format!("c_{}", self.claims.len());
                    self.claims.push(NamedClaim {
                        id,
                        canonical_label,
                        arabic_label,
                        lean_name,
                        layer,
                        source_file: file_name.to_string(),
                        formula: rem,
                        dependencies: Vec::new(),
                        span: *span,
                    });
                }
                Item::Directive { directive, span } => {
                    self.raw_directives.push(directive.clone());
                    let kind = match directive {
                        DirectiveKind::Tahqiq { target } => LoweredDirectiveKind::Tahqiq {
                            target_canonical: target.canonical.clone(),
                            target_arabic: target.raw.clone(),
                        },
                        DirectiveKind::Man { premise, claim } => LoweredDirectiveKind::Man {
                            premise_canonical: premise.canonical.clone(),
                            premise_arabic: premise.raw.clone(),
                            claim_canonical: claim.as_ref().map(|c| c.canonical.clone()),
                            claim_arabic: claim.as_ref().map(|c| c.raw.clone()),
                        },
                        DirectiveKind::Naqd { target } => LoweredDirectiveKind::Naqd {
                            target_canonical: target.canonical.clone(),
                            target_arabic: target.raw.clone(),
                        },
                        DirectiveKind::FahsItisaq => LoweredDirectiveKind::FahsItisaq,
                        DirectiveKind::FahsMusadara { claim } => {
                            LoweredDirectiveKind::FahsMusadara {
                                claim_canonical: claim.as_ref().map(|c| c.canonical.clone()),
                                claim_arabic: claim.as_ref().map(|c| c.raw.clone()),
                            }
                        }
                        DirectiveKind::Taqyid {
                            premise,
                            qualification,
                            claim,
                        } => {
                            let qual = self.lower_formula(qualification);
                            LoweredDirectiveKind::Taqyid {
                                premise_canonical: premise.canonical.clone(),
                                premise_arabic: premise.raw.clone(),
                                qualification: qual,
                                claim_canonical: claim.as_ref().map(|c| c.canonical.clone()),
                                claim_arabic: claim.as_ref().map(|c| c.raw.clone()),
                            }
                        }
                    };
                    self.directives.push(LoweredDirective {
                        kind,
                        source_file: file_name.to_string(),
                        span: *span,
                    });
                }
            }
        }
    }

    fn lower_relation_rule(
        &mut self,
        prop: RelationProperty,
        rid: RelId,
        target: Option<RelId>,
    ) -> ModalFormula {
        let x = self.fresh_var();
        let y = self.fresh_var();
        let z = self.fresh_var();
        match prop {
            RelationProperty::Transitive => ModalFormula::Box(Box::new(ModalFormula::Forall(
                x,
                Box::new(ModalFormula::Forall(
                    y,
                    Box::new(ModalFormula::Forall(
                        z,
                        Box::new(ModalFormula::Implies(
                            Box::new(ModalFormula::And(vec![
                                ModalFormula::Rel(rid, EntityRef::Var(x), EntityRef::Var(y)),
                                ModalFormula::Rel(rid, EntityRef::Var(y), EntityRef::Var(z)),
                            ])),
                            Box::new(ModalFormula::Rel(
                                rid,
                                EntityRef::Var(x),
                                EntityRef::Var(z),
                            )),
                        )),
                    )),
                )),
            ))),
            RelationProperty::Irreflexive => ModalFormula::Box(Box::new(ModalFormula::Forall(
                x,
                Box::new(ModalFormula::Not(Box::new(ModalFormula::Rel(
                    rid,
                    EntityRef::Var(x),
                    EntityRef::Var(x),
                )))),
            ))),
            RelationProperty::Asymmetric => ModalFormula::Box(Box::new(ModalFormula::Forall(
                x,
                Box::new(ModalFormula::Forall(
                    y,
                    Box::new(ModalFormula::Implies(
                        Box::new(ModalFormula::Rel(
                            rid,
                            EntityRef::Var(x),
                            EntityRef::Var(y),
                        )),
                        Box::new(ModalFormula::Not(Box::new(ModalFormula::Rel(
                            rid,
                            EntityRef::Var(y),
                            EntityRef::Var(x),
                        )))),
                    )),
                )),
            ))),
            RelationProperty::Reflexive => ModalFormula::Box(Box::new(ModalFormula::Forall(
                x,
                Box::new(ModalFormula::Rel(rid, EntityRef::Var(x), EntityRef::Var(x))),
            ))),
            RelationProperty::Symmetric => ModalFormula::Box(Box::new(ModalFormula::Forall(
                x,
                Box::new(ModalFormula::Forall(
                    y,
                    Box::new(ModalFormula::Implies(
                        Box::new(ModalFormula::Rel(
                            rid,
                            EntityRef::Var(x),
                            EntityRef::Var(y),
                        )),
                        Box::new(ModalFormula::Rel(
                            rid,
                            EntityRef::Var(y),
                            EntityRef::Var(x),
                        )),
                    )),
                )),
            ))),
            RelationProperty::Functional => ModalFormula::Box(Box::new(ModalFormula::Forall(
                x,
                Box::new(ModalFormula::Forall(
                    y,
                    Box::new(ModalFormula::Forall(
                        z,
                        Box::new(ModalFormula::Implies(
                            Box::new(ModalFormula::And(vec![
                                ModalFormula::Rel(rid, EntityRef::Var(x), EntityRef::Var(y)),
                                ModalFormula::Rel(rid, EntityRef::Var(x), EntityRef::Var(z)),
                            ])),
                            Box::new(ModalFormula::Eq(EntityRef::Var(y), EntityRef::Var(z))),
                        )),
                    )),
                )),
            ))),
            RelationProperty::SubRelation => {
                let target_id = target.unwrap_or(rid);
                ModalFormula::Box(Box::new(ModalFormula::Forall(
                    x,
                    Box::new(ModalFormula::Forall(
                        y,
                        Box::new(ModalFormula::Implies(
                            Box::new(ModalFormula::Rel(
                                rid,
                                EntityRef::Var(x),
                                EntityRef::Var(y),
                            )),
                            Box::new(ModalFormula::Rel(
                                target_id,
                                EntityRef::Var(x),
                                EntityRef::Var(y),
                            )),
                        )),
                    )),
                )))
            }
            RelationProperty::Rigid => ModalFormula::Forall(
                x,
                Box::new(ModalFormula::Forall(
                    y,
                    Box::new(ModalFormula::Implies(
                        Box::new(ModalFormula::Diamond(Box::new(ModalFormula::Rel(
                            rid,
                            EntityRef::Var(x),
                            EntityRef::Var(y),
                        )))),
                        Box::new(ModalFormula::Box(Box::new(ModalFormula::Rel(
                            rid,
                            EntityRef::Var(x),
                            EntityRef::Var(y),
                        )))),
                    )),
                )),
            ),
        }
    }

    fn lower_concept(&mut self, expr: &ConceptExpr, subj: EntityRef) -> ModalFormula {
        match expr {
            ConceptExpr::Atom(term) => {
                let pid = self.intern_pred(term);
                ModalFormula::Pred(pid, subj)
            }
            ConceptExpr::Not(inner) => {
                ModalFormula::Not(Box::new(self.lower_concept(inner, subj)))
            }
            ConceptExpr::And(a, b) => ModalFormula::And(vec![
                self.lower_concept(a, subj.clone()),
                self.lower_concept(b, subj),
            ]),
            ConceptExpr::Or(a, b) => ModalFormula::Or(vec![
                self.lower_concept(a, subj.clone()),
                self.lower_concept(b, subj),
            ]),
            ConceptExpr::HasRelation {
                relation,
                quantifier,
                object,
                distinct_from_self,
                negated,
            } => {
                let rid = self.intern_rel(relation);
                let obj_pid = self.intern_pred(object);
                let y = self.fresh_var();
                let mut rel_atom = ModalFormula::Rel(rid, subj.clone(), EntityRef::Var(y));
                if *distinct_from_self {
                    rel_atom = ModalFormula::And(vec![
                        rel_atom,
                        ModalFormula::Not(Box::new(ModalFormula::Eq(
                            EntityRef::Var(y),
                            subj.clone(),
                        ))),
                    ]);
                }
                let base = match quantifier {
                    RelQuantifier::Some | RelQuantifier::Entity => ModalFormula::Exists(
                        y,
                        Box::new(ModalFormula::And(vec![
                            ModalFormula::Pred(obj_pid, EntityRef::Var(y)),
                            rel_atom,
                        ])),
                    ),
                    RelQuantifier::Every => ModalFormula::Forall(
                        y,
                        Box::new(ModalFormula::Implies(
                            Box::new(ModalFormula::Pred(obj_pid, EntityRef::Var(y))),
                            Box::new(rel_atom),
                        )),
                    ),
                };
                if *negated {
                    ModalFormula::Not(Box::new(base))
                } else {
                    base
                }
            }
            ConceptExpr::RelToEntity {
                relation,
                entity,
                negated,
            } => {
                let rid = self.intern_rel(relation);
                let eid = self.intern_entity(entity);
                let atom = ModalFormula::Rel(rid, subj, EntityRef::Const(eid));
                if *negated {
                    ModalFormula::Not(Box::new(atom))
                } else {
                    atom
                }
            }
            ConceptExpr::RelSelf { relation, negated } => {
                let rid = self.intern_rel(relation);
                let atom = ModalFormula::Rel(rid, subj.clone(), subj);
                if *negated {
                    ModalFormula::Not(Box::new(atom))
                } else {
                    atom
                }
            }
        }
    }

    fn lower_formula(&mut self, f: &Formula) -> ModalFormula {
        match f {
            Formula::Categorical {
                quantifier,
                subject,
                predicate,
                modality,
                ..
            } => {
                let spid = self.intern_pred(subject);
                let x = self.fresh_var();
                let pred_f = self.lower_concept(predicate, EntityRef::Var(x));

                if *modality == Modality::SpecialPossible && *quantifier == Quantifier::Every {
                    // Authentic Avicennan *de re* two-sided contingency for every S:
                    return ModalFormula::Forall(
                        x,
                        Box::new(ModalFormula::Implies(
                            Box::new(ModalFormula::Actual(Box::new(ModalFormula::Pred(
                                spid,
                                EntityRef::Var(x),
                            )))),
                            Box::new(ModalFormula::And(vec![
                                ModalFormula::Diamond(Box::new(pred_f.clone())),
                                ModalFormula::Diamond(Box::new(ModalFormula::Not(Box::new(
                                    pred_f,
                                )))),
                            ])),
                        )),
                    );
                }

                let inner = match quantifier {
                    Quantifier::Every => ModalFormula::Forall(
                        x,
                        Box::new(ModalFormula::Implies(
                            Box::new(ModalFormula::Pred(spid, EntityRef::Var(x))),
                            Box::new(pred_f),
                        )),
                    ),
                    Quantifier::No => ModalFormula::Forall(
                        x,
                        Box::new(ModalFormula::Implies(
                            Box::new(ModalFormula::Pred(spid, EntityRef::Var(x))),
                            Box::new(ModalFormula::Not(Box::new(pred_f))),
                        )),
                    ),
                    Quantifier::Some => ModalFormula::Exists(
                        x,
                        Box::new(ModalFormula::And(vec![
                            ModalFormula::Pred(spid, EntityRef::Var(x)),
                            pred_f,
                        ])),
                    ),
                    Quantifier::NotSome => ModalFormula::Exists(
                        x,
                        Box::new(ModalFormula::And(vec![
                            ModalFormula::Pred(spid, EntityRef::Var(x)),
                            ModalFormula::Not(Box::new(pred_f)),
                        ])),
                    ),
                };
                inner.wrap_modality(*modality)
            }
            Formula::Singular {
                entity,
                predicate,
                modality,
                ..
            } => {
                let eid = self.intern_entity(entity);
                let inner = self.lower_concept(predicate, EntityRef::Const(eid));
                inner.wrap_modality(*modality)
            }
            Formula::RelationalSingular {
                subject,
                relation,
                object,
                negated,
                modality,
                ..
            } => {
                let sid = self.intern_entity(subject);
                let rid = self.intern_rel(relation);
                let oid = self.intern_entity(object);
                let atom = ModalFormula::Rel(rid, EntityRef::Const(sid), EntityRef::Const(oid));
                let inner = if *negated {
                    ModalFormula::Not(Box::new(atom))
                } else {
                    atom
                };
                inner.wrap_modality(*modality)
            }
            Formula::Existential {
                negated,
                concept,
                modality,
                ..
            } => {
                let x = self.fresh_var();
                let c = self.lower_concept(concept, EntityRef::Var(x));
                let ex = ModalFormula::Exists(x, Box::new(c));
                let inner = if *negated {
                    ModalFormula::Not(Box::new(ex))
                } else {
                    ex
                };
                inner.wrap_modality(*modality)
            }
            Formula::Unique {
                concept, modality, ..
            } => {
                let pid = self.intern_pred(concept);
                let x = self.fresh_var();
                let y = self.fresh_var();
                let uniq = ModalFormula::Forall(
                    x,
                    Box::new(ModalFormula::Forall(
                        y,
                        Box::new(ModalFormula::Implies(
                            Box::new(ModalFormula::And(vec![
                                ModalFormula::Pred(pid, EntityRef::Var(x)),
                                ModalFormula::Pred(pid, EntityRef::Var(y)),
                            ])),
                            Box::new(ModalFormula::Eq(EntityRef::Var(x), EntityRef::Var(y))),
                        )),
                    )),
                );
                uniq.wrap_modality(*modality)
            }
            Formula::DistinctEntities {
                left,
                right,
                negated,
                modality,
                ..
            } => {
                let lid = self.intern_entity(left);
                let rid = self.intern_entity(right);
                let eq = ModalFormula::Eq(EntityRef::Const(lid), EntityRef::Const(rid));
                let inner = if *negated {
                    eq
                } else {
                    ModalFormula::Not(Box::new(eq))
                };
                inner.wrap_modality(*modality)
            }
            Formula::UniversalConditional {
                antecedent,
                consequent,
                modality,
                ..
            } => {
                let x = self.fresh_var();
                let ant = self.lower_concept(antecedent, EntityRef::Var(x));
                let con = self.lower_concept(consequent, EntityRef::Var(x));
                let core = ModalFormula::Forall(
                    x,
                    Box::new(ModalFormula::Implies(Box::new(ant), Box::new(con))),
                );
                core.wrap_modality(*modality)
            }
            Formula::RelationalImplication {
                subject_filter,
                fixed_subject,
                relation,
                object_filter,
                consequent,
                modality,
                ..
            } => {
                let rid = self.intern_rel(relation);
                let opid = self.intern_pred(object_filter);
                let y = self.fresh_var();
                let con = self.lower_concept(consequent, EntityRef::Var(y));

                let core = if let Some(sf) = subject_filter {
                    let spid = self.intern_pred(sf);
                    let x = self.fresh_var();
                    ModalFormula::Forall(
                        x,
                        Box::new(ModalFormula::Forall(
                            y,
                            Box::new(ModalFormula::Implies(
                                Box::new(ModalFormula::And(vec![
                                    ModalFormula::Pred(spid, EntityRef::Var(x)),
                                    ModalFormula::Pred(opid, EntityRef::Var(y)),
                                    ModalFormula::Rel(rid, EntityRef::Var(x), EntityRef::Var(y)),
                                ])),
                                Box::new(con),
                            )),
                        )),
                    )
                } else {
                    let subj_term = fixed_subject.as_ref().expect("fixed subject");
                    let sid = self.intern_entity(subj_term);
                    ModalFormula::Forall(
                        y,
                        Box::new(ModalFormula::Implies(
                            Box::new(ModalFormula::And(vec![
                                ModalFormula::Pred(opid, EntityRef::Var(y)),
                                ModalFormula::Rel(rid, EntityRef::Const(sid), EntityRef::Var(y)),
                            ])),
                            Box::new(con),
                        )),
                    )
                };
                core.wrap_modality(*modality)
            }
            Formula::Conditional {
                antecedent,
                consequent,
                modality,
                ..
            } => {
                let a = self.lower_formula(antecedent);
                let c = self.lower_formula(consequent);
                let imp = ModalFormula::Implies(Box::new(a), Box::new(c));
                let frame = self.bibliography.frame.unwrap_or(FrameKind::S5);
                // In S5, a conditional whose antecedent and consequent are already world-closed
                // does not need a redundant outer `Box`/`Actual` world quantifier.
                if imp.is_world_closed_for(frame)
                    && matches!(
                        modality,
                        Modality::Necessary | Modality::Actual
                    )
                {
                    imp
                } else {
                    imp.wrap_modality(*modality)
                }
            }
            Formula::Disjunction {
                kind,
                branches,
                modality,
                ..
            } => {
                let lowered_branches: Vec<ModalFormula> =
                    branches.iter().map(|b| self.lower_formula(b)).collect();
                let body = build_disjunction_formula(*kind, lowered_branches);
                body.wrap_modality(*modality)
            }
            Formula::Conjunction { left, right, .. } => {
                let l = self.lower_formula(left);
                let r = self.lower_formula(right);
                ModalFormula::And(vec![l, r])
            }
            Formula::Negation { inner, .. } => {
                ModalFormula::Not(Box::new(self.lower_formula(inner)))
            }
            Formula::Modal {
                modality, inner, ..
            } => {
                let i = self.lower_formula(inner);
                i.wrap_modality(*modality)
            }
            Formula::Exception { inner, .. } => self.lower_formula(inner),
            Formula::RelationRuleFormula {
                property,
                relation,
                target_relation,
                ..
            } => {
                let rid = self.intern_rel(relation);
                let target_rid = target_relation.as_ref().map(|t| self.intern_rel(t));
                self.lower_relation_rule(*property, rid, target_rid)
            }
        }
    }

    fn finish(self) -> KripkeModule {
        let frame = self.bibliography.frame.unwrap_or(FrameKind::S5);
        KripkeModule {
            name: self.name,
            frame,
            bibliography: self.bibliography,
            source_files: self.source_files,
            entities: self.entities,
            predicates: self.predicates,
            relations: self.relations,
            assertions: self.assertions,
            claims: self.claims,
            directives: self.directives,
            definition_edges: self.definition_edges,
            raw_directives: self.raw_directives,
        }
    }
}

fn build_disjunction_formula(
    kind: DisjunctionKind,
    branches: Vec<ModalFormula>,
) -> ModalFormula {
    if branches.is_empty() {
        return ModalFormula::False;
    }
    if branches.len() == 1 {
        return branches.into_iter().next().unwrap();
    }
    let at_least_one = ModalFormula::Or(branches.clone());
    let mut pairwise_mutex = Vec::new();
    for i in 0..branches.len() {
        for j in (i + 1)..branches.len() {
            pairwise_mutex.push(ModalFormula::Not(Box::new(ModalFormula::And(vec![
                branches[i].clone(),
                branches[j].clone(),
            ]))));
        }
    }
    match kind {
        DisjunctionKind::ManiatKhuluw => at_least_one,
        DisjunctionKind::ManiatJam => ModalFormula::And(pairwise_mutex),
        DisjunctionKind::Haqiqiyya => {
            let mut all = vec![at_least_one];
            all.extend(pairwise_mutex);
            ModalFormula::And(all)
        }
    }
}

fn collect_concept_atoms(expr: &ConceptExpr, out: &mut Vec<String>) {
    match expr {
        ConceptExpr::Atom(t) => out.push(t.canonical.clone()),
        ConceptExpr::Not(e) => collect_concept_atoms(e, out),
        ConceptExpr::And(a, b) | ConceptExpr::Or(a, b) => {
            collect_concept_atoms(a, out);
            collect_concept_atoms(b, out);
        }
        ConceptExpr::HasRelation { object, .. } => out.push(object.canonical.clone()),
        ConceptExpr::RelToEntity { .. } | ConceptExpr::RelSelf { .. } => {}
    }
}
