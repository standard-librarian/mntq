use indexmap::IndexMap;
use razi_syntax::{Bibliography, DirectiveKind, FrameKind, Modality, Span};
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Serialize, Deserialize)]
pub struct EntityId(pub usize);

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Serialize, Deserialize)]
pub struct PredId(pub usize);

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Serialize, Deserialize)]
pub struct RelId(pub usize);

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Serialize, Deserialize)]
pub struct VarId(pub usize);

#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum EntityRef {
    Const(EntityId),
    Var(VarId),
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct SymbolInfo {
    pub id: usize,
    pub canonical: String,
    pub arabic_name: String,
    pub smt_name: String,
    pub lean_name: String,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum TextLayer {
    UmurAmma,
    Matn,
    Sharh,
    Hashiya,
}

impl TextLayer {
    pub fn arabic_name(self) -> &'static str {
        match self {
            TextLayer::UmurAmma => "الأمور العامة",
            TextLayer::Matn => "المتن",
            TextLayer::Sharh => "الشرح",
            TextLayer::Hashiya => "الحاشية",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum AssertionKind {
    Definition,
    Partition,
    Premise,
    RelationRule,
    QiyasKhulf,
    SabrWaTaqsim,
}

impl AssertionKind {
    pub fn arabic_name(self) -> &'static str {
        match self {
            AssertionKind::Definition => "حدّ / تعريف",
            AssertionKind::Partition => "تقسيم",
            AssertionKind::Premise => "مقدمة",
            AssertionKind::RelationRule => "قاعدة علاقة",
            AssertionKind::QiyasKhulf => "قياس الخلف",
            AssertionKind::SabrWaTaqsim => "السبر والتقسيم",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct NamedAssertion {
    pub id: String,
    pub canonical_label: String,
    pub arabic_label: String,
    pub smt_label: String,
    pub kind: AssertionKind,
    pub layer: TextLayer,
    pub source_file: String,
    pub formula: ModalFormula,
    pub dependencies: Vec<String>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct NamedClaim {
    pub id: String,
    pub canonical_label: String,
    pub arabic_label: String,
    pub lean_name: String,
    pub layer: TextLayer,
    pub source_file: String,
    pub formula: ModalFormula,
    pub dependencies: Vec<String>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct LoweredDirective {
    pub kind: LoweredDirectiveKind,
    pub source_file: String,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum LoweredDirectiveKind {
    Tahqiq {
        target_canonical: String,
        target_arabic: String,
    },
    Man {
        premise_canonical: String,
        premise_arabic: String,
        claim_canonical: Option<String>,
        claim_arabic: Option<String>,
    },
    Naqd {
        target_canonical: String,
        target_arabic: String,
    },
    FahsItisaq,
    FahsMusadara {
        claim_canonical: Option<String>,
        claim_arabic: Option<String>,
    },
    Taqyid {
        premise_canonical: String,
        premise_arabic: String,
        qualification: ModalFormula,
        claim_canonical: Option<String>,
        claim_arabic: Option<String>,
    },
}

/// Typed Kripke Modal First-Order Logic Formula.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum ModalFormula {
    True,
    False,
    Pred(PredId, EntityRef),
    Rel(RelId, EntityRef, EntityRef),
    Eq(EntityRef, EntityRef),
    Not(Box<ModalFormula>),
    And(Vec<ModalFormula>),
    Or(Vec<ModalFormula>),
    Implies(Box<ModalFormula>, Box<ModalFormula>),
    Iff(Box<ModalFormula>, Box<ModalFormula>),
    Forall(VarId, Box<ModalFormula>),
    Exists(VarId, Box<ModalFormula>),
    /// `□ φ` — holds in all accessible worlds
    Box(Box<ModalFormula>),
    /// `◇ φ` — holds in at least one accessible world
    Diamond(Box<ModalFormula>),
    /// `دائماً φ` — perpetual across accessible states
    Perpetual(Box<ModalFormula>),
    /// `بالفعل φ` — holds in the actual world `w0`
    Actual(Box<ModalFormula>),
}

impl ModalFormula {
    pub fn wrap_modality(self, modality: Modality) -> Self {
        match modality {
            Modality::Necessary => ModalFormula::Box(Box::new(self)),
            Modality::GeneralPossible => ModalFormula::Diamond(Box::new(self)),
            Modality::SpecialPossible => ModalFormula::And(vec![
                ModalFormula::Diamond(Box::new(self.clone())),
                ModalFormula::Diamond(Box::new(ModalFormula::Not(Box::new(self)))),
            ]),
            Modality::Actual => ModalFormula::Actual(Box::new(self)),
            Modality::Perpetual => ModalFormula::Perpetual(Box::new(self)),
            Modality::Impossible => ModalFormula::Box(Box::new(ModalFormula::Not(Box::new(self)))),
        }
    }

    pub fn uses_modalities(&self) -> bool {
        match self {
            ModalFormula::Box(_)
            | ModalFormula::Diamond(_)
            | ModalFormula::Perpetual(_)
            | ModalFormula::Actual(_) => true,
            ModalFormula::Not(f) | ModalFormula::Forall(_, f) | ModalFormula::Exists(_, f) => {
                f.uses_modalities()
            }
            ModalFormula::And(fs) | ModalFormula::Or(fs) => fs.iter().any(|f| f.uses_modalities()),
            ModalFormula::Implies(a, b) | ModalFormula::Iff(a, b) => {
                a.uses_modalities() || b.uses_modalities()
            }
            _ => false,
        }
    }

    /// True if evaluating this formula does not depend on the current world parameter
    /// for the given `FrameKind`.
    /// Note: `Perpetual` (`دائماً`) uses temporal accessibility `temp(w, w')` and is NEVER world-closed.
    /// `Box`/`Diamond` are world-closed only in `S5` (universal alethic accessibility).
    pub fn is_world_closed_for(&self, frame: FrameKind) -> bool {
        match self {
            ModalFormula::True | ModalFormula::False | ModalFormula::Eq(_, _) => true,
            ModalFormula::Pred(_, _) | ModalFormula::Rel(_, _, _) => false,
            ModalFormula::Actual(_) => true,
            ModalFormula::Perpetual(_) => false,
            ModalFormula::Box(_) | ModalFormula::Diamond(_) => frame == FrameKind::S5,
            ModalFormula::Not(f) | ModalFormula::Forall(_, f) | ModalFormula::Exists(_, f) => {
                f.is_world_closed_for(frame)
            }
            ModalFormula::And(fs) | ModalFormula::Or(fs) => {
                fs.iter().all(|f| f.is_world_closed_for(frame))
            }
            ModalFormula::Implies(a, b) | ModalFormula::Iff(a, b) => {
                a.is_world_closed_for(frame) && b.is_world_closed_for(frame)
            }
        }
    }

    /// Pretty Kripke Modal FOL rendering (used for hover tooltips & technical reports, never required as user input).
    pub fn pretty_kripke(&self, module: &KripkeModule) -> String {
        match self {
            ModalFormula::True => "⊤".into(),
            ModalFormula::False => "⊥".into(),
            ModalFormula::Pred(p, e) => {
                let pname = module.pred_arabic(*p);
                format!("{pname}({})", fmt_eref(e, module))
            }
            ModalFormula::Rel(r, a, b) => {
                let rname = module.rel_arabic(*r);
                format!(
                    "{rname}({}, {})",
                    fmt_eref(a, module),
                    fmt_eref(b, module)
                )
            }
            ModalFormula::Eq(a, b) => {
                format!("{} = {}", fmt_eref(a, module), fmt_eref(b, module))
            }
            ModalFormula::Not(f) => format!("¬({})", f.pretty_kripke(module)),
            ModalFormula::And(fs) => fs
                .iter()
                .map(|f| f.pretty_kripke(module))
                .collect::<Vec<_>>()
                .join(" ∧ "),
            ModalFormula::Or(fs) => fs
                .iter()
                .map(|f| f.pretty_kripke(module))
                .collect::<Vec<_>>()
                .join(" ∨ "),
            ModalFormula::Implies(a, b) => {
                format!("({} → {})", a.pretty_kripke(module), b.pretty_kripke(module))
            }
            ModalFormula::Iff(a, b) => {
                format!("({} ↔ {})", a.pretty_kripke(module), b.pretty_kripke(module))
            }
            ModalFormula::Forall(v, f) => format!("∀x{}. ({})", v.0, f.pretty_kripke(module)),
            ModalFormula::Exists(v, f) => format!("∃x{}. ({})", v.0, f.pretty_kripke(module)),
            ModalFormula::Box(f) => format!("□({})", f.pretty_kripke(module)),
            ModalFormula::Diamond(f) => format!("◇({})", f.pretty_kripke(module)),
            ModalFormula::Perpetual(f) => format!("□_دائم({})", f.pretty_kripke(module)),
            ModalFormula::Actual(f) => format!("@w₀({})", f.pretty_kripke(module)),
        }
    }
}

fn fmt_eref(e: &EntityRef, module: &KripkeModule) -> String {
    match e {
        EntityRef::Const(id) => module.entity_arabic(*id).to_string(),
        EntityRef::Var(v) => format!("x{}", v.0),
    }
}

/// Complete lowered Kripke Modal FOL module (single or multi-file Matn/Sharh/Hashiya).
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct KripkeModule {
    pub name: String,
    pub frame: FrameKind,
    pub bibliography: Bibliography,
    pub source_files: Vec<String>,
    pub entities: IndexMap<String, SymbolInfo>,
    pub predicates: IndexMap<String, SymbolInfo>,
    pub relations: IndexMap<String, SymbolInfo>,
    pub assertions: Vec<NamedAssertion>,
    pub claims: Vec<NamedClaim>,
    pub directives: Vec<LoweredDirective>,
    /// Definitional edges `(defined_concept_canonical, used_concept_canonical)` for *Dawr* checking.
    pub definition_edges: Vec<(String, String, String, Span)>,
    /// Raw AST directives kept for reporting.
    pub raw_directives: Vec<DirectiveKind>,
}

impl KripkeModule {
    pub fn entity_arabic(&self, id: EntityId) -> &str {
        self.entities
            .values()
            .find(|s| s.id == id.0)
            .map(|s| s.arabic_name.as_str())
            .unwrap_or("ذات")
    }

    pub fn pred_arabic(&self, id: PredId) -> &str {
        self.predicates
            .values()
            .find(|s| s.id == id.0)
            .map(|s| s.arabic_name.as_str())
            .unwrap_or("مفهوم")
    }

    pub fn rel_arabic(&self, id: RelId) -> &str {
        self.relations
            .values()
            .find(|s| s.id == id.0)
            .map(|s| s.arabic_name.as_str())
            .unwrap_or("علاقة")
    }

    pub fn entity_by_id(&self, id: EntityId) -> Option<&SymbolInfo> {
        self.entities.values().find(|s| s.id == id.0)
    }

    pub fn pred_by_id(&self, id: PredId) -> Option<&SymbolInfo> {
        self.predicates.values().find(|s| s.id == id.0)
    }

    pub fn rel_by_id(&self, id: RelId) -> Option<&SymbolInfo> {
        self.relations.values().find(|s| s.id == id.0)
    }

    pub fn find_claim(&self, target_canonical: &str) -> Option<&NamedClaim> {
        self.claims
            .iter()
            .find(|c| c.canonical_label == target_canonical)
    }

    pub fn find_assertion(&self, target_canonical: &str) -> Option<&NamedAssertion> {
        self.assertions
            .iter()
            .find(|a| a.canonical_label == target_canonical)
    }
}
