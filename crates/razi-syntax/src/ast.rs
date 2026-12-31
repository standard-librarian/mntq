use serde::{Deserialize, Serialize};

/// Exact byte span in the original UTF-8 `.mntq` source file.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize, Default)]
pub struct Span {
    pub start: usize,
    pub end: usize,
}

impl Span {
    pub fn new(start: usize, end: usize) -> Self {
        Self { start, end }
    }

    pub fn merge(self, other: Span) -> Self {
        Self {
            start: self.start.min(other.start),
            end: self.end.max(other.end),
        }
    }

    pub fn len(self) -> usize {
        self.end.saturating_sub(self.start)
    }

    pub fn is_empty(self) -> bool {
        self.len() == 0
    }
}

impl From<Span> for miette::SourceSpan {
    fn from(span: Span) -> Self {
        miette::SourceSpan::new(span.start.into(), span.len())
    }
}

/// Normalize Arabic diacritics (tashkeel), tatweel, and hamza/alef variants
/// for reliable identifier and keyword matching while preserving display text.
pub fn normalize_arabic(input: &str) -> String {
    let mut out = String::with_capacity(input.len());
    for ch in input.chars() {
        match ch {
            // Arabic tashkeel / harakat + tatweel
            '\u{064B}'..='\u{065F}' | '\u{0670}' | '\u{0640}' => continue,
            // Normalize alef variants for canonical keys
            'أ' | 'إ' | 'آ' => out.push('ا'),
            // Normalize taa marbuta / alef maksura gently? Keep ة and ى distinct for classical terms,
            // except whitespace collapsing handled below.
            _ => out.push(ch),
        }
    }
    out.split_whitespace().collect::<Vec<_>>().join(" ")
}

/// A bracketed or named classical Arabic concept/term with canonical key and span.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Term {
    pub raw: String,
    pub canonical: String,
    pub span: Span,
}

impl Term {
    pub fn new(raw: impl Into<String>, span: Span) -> Self {
        let raw = raw.into().trim().to_string();
        let canonical = normalize_arabic(&raw);
        Self {
            raw,
            canonical,
            span,
        }
    }
}

/// Alethic Kripke modal frame kind (`إطار: K | T | K4 | S4 | S5`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Default, Serialize, Deserialize)]
pub enum FrameKind {
    /// Basic normal modal logic K (no frame restrictions on `acc`)
    K,
    /// Reflexive alethic frame T (`□φ → φ`)
    T,
    /// Transitive frame K4 (`□φ → □□φ`)
    K4,
    /// Reflexive + transitive frame S4
    S4,
    /// Equivalence / universal alethic frame S5 (Avicennan–Razi metaphysical necessity, default)
    #[default]
    S5,
}

impl FrameKind {
    pub fn as_str(self) -> &'static str {
        match self {
            FrameKind::K => "K",
            FrameKind::T => "T",
            FrameKind::K4 => "K4",
            FrameKind::S4 => "S4",
            FrameKind::S5 => "S5",
        }
    }

    pub fn arabic_name(self) -> &'static str {
        match self {
            FrameKind::K => "إطار K (أساسي بلا انعكاس)",
            FrameKind::T => "إطار T (انعكاسي)",
            FrameKind::K4 => "إطار K4 (متعدٍّ)",
            FrameKind::S4 => "إطار S4 (انعكاسي متعدٍّ)",
            FrameKind::S5 => "إطار S5 (الضرورة العقلية السينوية–الرازية)",
        }
    }
}

/// Bibliographic metadata attached to a `.mntq` text.
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct Bibliography {
    pub kitab: Option<String>,
    pub musannif: Option<String>,
    pub matn: Option<String>,
    pub sharh: Option<String>,
    pub hashiya: Option<String>,
    pub frame: Option<FrameKind>,
    pub original_texts: Vec<SpannedString>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct SpannedString {
    pub text: String,
    pub span: Span,
}

/// Top-level `.mntq` document.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Document {
    pub bibliography: Bibliography,
    pub imports: Vec<ImportDecl>,
    pub items: Vec<Item>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ImportDecl {
    pub path: String,
    pub span: Span,
}

/// Top-level items in a `.mntq` file.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum Item {
    /// `مسألة [اسم]:` (section/issue heading)
    Masalah {
        name: Term,
        span: Span,
    },
    /// `ذات: [العالم].` or `فرد: [العالم] من [موجود].`
    EntityDecl {
        entity: Term,
        kind: Option<Term>,
        span: Span,
    },
    /// `حدّ: [A] هو ...`
    Definition {
        label: Option<Term>,
        definiendum: Term,
        definiens: ConceptExpr,
        span: Span,
    },
    /// `تقسيم (منفصلة حقيقية|مانعة جمع|مانعة خلو): كل [X] إما [A] وإما [B]...`
    Partition {
        label: Option<Term>,
        disj_kind: DisjunctionKind,
        domain: Term,
        branches: Vec<Term>,
        modality: Modality,
        span: Span,
    },
    /// Named or unnamed premise (`مقدمة [اسم]: ...` or bare statement)
    Premise {
        label: Term,
        formula: Formula,
        dependencies: Vec<Term>,
        span: Span,
    },
    /// Conclusion / Claim (`دعوى [اسم]: ...` or `مطلوب [اسم]: ...` or `نتيجة [اسم]: ...`)
    Claim {
        label: Term,
        formula: Formula,
        dependencies: Vec<Term>,
        span: Span,
    },
    /// Relational axiom rule (`قاعدة علاقة (تعدّي|لا انعكاس|لا تماثل|انعكاس|وحدانية): [علاقة].`)
    RelationRule {
        label: Option<Term>,
        property: RelationProperty,
        relation: Term,
        target_relation: Option<Term>,
        span: Span,
    },
    /// *Qiyas al-Khulf* (reductio ad absurdum) block
    QiyasKhulf {
        label: Option<Term>,
        assumption: Formula,
        absurdity: Formula,
        conclusion: Formula,
        span: Span,
    },
    /// *Sabr wa Taqsim* (disjunctive elimination) block
    SabrWaTaqsim {
        label: Option<Term>,
        alternatives: Vec<Formula>,
        refuted: Vec<Formula>,
        remaining: Formula,
        span: Span,
    },
    /// *Adab al-Bahth wal-Munazara* (*Hashiya*) directive
    Directive {
        directive: DirectiveKind,
        span: Span,
    },
}

/// Avicennan–Shamsiyya modalities (*الموجهات*).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum Modality {
    /// `بالضرورة` (`□` — all accessible worlds)
    Necessary,
    /// `بالإمكان العام` (`◇` — some accessible world)
    GeneralPossible,
    /// `بالإمكان الخاص` (`◇P ∧ ◇¬P` — two-sided contingency)
    SpecialPossible,
    /// `بالفعل` (`P@w₀` — actual world)
    Actual,
    /// `دائماً` (perpetual across accessible worlds/states)
    Perpetual,
    /// `بالامتناع` (`□¬P` — impossible in all accessible worlds)
    Impossible,
}

impl Modality {
    pub fn arabic_name(self) -> &'static str {
        match self {
            Modality::Necessary => "بالضرورة",
            Modality::GeneralPossible => "بالإمكان العام",
            Modality::SpecialPossible => "بالإمكان الخاص",
            Modality::Actual => "بالفعل",
            Modality::Perpetual => "دائماً",
            Modality::Impossible => "بالامتناع",
        }
    }
}

/// Classical Arabic disjunctive types (*المنفصلات*).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum DisjunctionKind {
    /// `منفصلة حقيقية` (exclusive OR: exactly one holds)
    Haqiqiyya,
    /// `مانعة جمع` (NAND: cannot both hold)
    ManiatJam,
    /// `مانعة خلو` (inclusive OR: at least one holds)
    ManiatKhuluw,
}

impl DisjunctionKind {
    pub fn arabic_name(self) -> &'static str {
        match self {
            DisjunctionKind::Haqiqiyya => "منفصلة حقيقية",
            DisjunctionKind::ManiatJam => "مانعة جمع",
            DisjunctionKind::ManiatKhuluw => "مانعة خلو",
        }
    }
}

/// Classical quantifiers (*الأسوار*).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum Quantifier {
    /// `كل` (Universal affirmative — موجبة كلية)
    Every,
    /// `لا شيء من` (Universal negative — سالبة كلية)
    No,
    /// `بعض` (Particular affirmative — موجبة جزئية)
    Some,
    /// `ليس بعض` (Particular negative — سالبة جزئية)
    NotSome,
}

/// Relational properties for post-classical relational logic (*النسب الإضافية وقياس المساواة*).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum RelationProperty {
    /// `تعدّي` (Transitive — underpins *Qiyas al-Musawah*)
    Transitive,
    /// `لا انعكاس` (Irreflexive)
    Irreflexive,
    /// `لا تماثل` (Asymmetric)
    Asymmetric,
    /// `انعكاس` (Reflexive)
    Reflexive,
    /// `تماثل` (Symmetric)
    Symmetric,
    /// `وحدانية` (Functional / unique target)
    Functional,
    /// `تضمين` (Sub-relation: `R1(x,y) -> R2(x,y)`)
    SubRelation,
    /// `استلزام` (Modal invariance / rigid relation across worlds)
    Rigid,
}

/// Concept expressions (used inside definitions and categorical predicates).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum ConceptExpr {
    /// `[واجب الوجود]`
    Atom(Term),
    /// `ليس [ممكن الوجود]` / `ما ليس بـ[ممكن الوجود]`
    Not(Box<ConceptExpr>),
    /// `[A] و[B]`
    And(Box<ConceptExpr>, Box<ConceptExpr>),
    /// `[A] أو [B]`
    Or(Box<ConceptExpr>, Box<ConceptExpr>),
    /// Relational concept: `له [مرجّح]` / `[محتاج إلى] بعض [مرجّح] (مغاير له)?`
    HasRelation {
        relation: Term,
        quantifier: RelQuantifier,
        object: Term,
        distinct_from_self: bool,
        negated: bool,
    },
    /// Relational concept targeting a specific individual: `[مغاير لـ] [العالم]`
    RelToEntity {
        relation: Term,
        entity: Term,
        negated: bool,
    },
    /// Reflexive relational concept: `[مرجّح لـ] نفسه` / `لا [مرجّح لـ] نفسه`
    RelSelf {
        relation: Term,
        negated: bool,
    },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum RelQuantifier {
    Some,
    Every,
    Entity,
}

/// Full classical Arabic *Mantiq* formula AST.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum Formula {
    /// Categorical modal proposition (*قضية حملية موجهة*):
    /// `كل [S] [P] بالضرورة.`
    Categorical {
        quantifier: Quantifier,
        subject: Term,
        predicate: ConceptExpr,
        modality: Modality,
        span: Span,
    },
    /// Singular / individual proposition (*قضية شخصية*):
    /// `[العالم] [ممكن الوجود] بالإمكان الخاص.`
    Singular {
        entity: Term,
        predicate: ConceptExpr,
        modality: Modality,
        span: Span,
    },
    /// Relational singular proposition:
    /// `[الكلام الأزلي] [يخبر بـ] [المضمون] بالضرورة.`
    RelationalSingular {
        subject: Term,
        relation: Term,
        object: Term,
        negated: bool,
        modality: Modality,
        span: Span,
    },
    /// Existential proposition: `يوجد [واجب الوجود] بالضرورة.` / `لا يوجد [مستحيل] بالضرورة.`
    Existential {
        negated: bool,
        concept: ConceptExpr,
        modality: Modality,
        span: Span,
    },
    /// Uniqueness proposition: `لا يوجد أكثر من [واجب الوجود] واحد بالضرورة.` / `ينحصر [واجب الوجود] في واحد بالضرورة.`
    Unique {
        concept: Term,
        modality: Modality,
        span: Span,
    },
    /// Two distinct entities exist: `يوجد اثنان من [واجب الوجود] متغايران`
    DistinctEntities {
        left: Term,
        right: Term,
        negated: bool,
        modality: Modality,
        span: Span,
    },
    /// Connected conditional (*شرطية متصلة*):
    /// `كلما كان الشيء [A] كان [B] بالضرورة.` -> quantified conditional
    UniversalConditional {
        antecedent: ConceptExpr,
        consequent: ConceptExpr,
        modality: Modality,
        span: Span,
    },
    /// Relational universal conditional (e.g., Ash'ari *Hasr al-Ta'alluqat* / Omniscience):
    /// `كلما كان [س] [يخبر بـ] [مضمون] كان [المضمون] [صادق] بالضرورة.`
    /// Or without variables: `كلما [يخبر بـ] [الكلام الأزلي] بـ[مضمون] كان [صادق] بالضرورة.`
    RelationalImplication {
        subject_filter: Option<Term>,
        fixed_subject: Option<Term>,
        relation: Term,
        object_filter: Term,
        consequent: ConceptExpr,
        modality: Modality,
        span: Span,
    },
    /// Propositional conditional (*شرطية متصلة قضوية*): `إذا <A> لزم <B> (modality)?`
    Conditional {
        antecedent: Box<Formula>,
        consequent: Box<Formula>,
        modality: Modality,
        span: Span,
    },
    /// Disjunctive (*شرطية منفصلة*): `إما <A> وإما <B> (حقيقية|مانعة جمع|مانعة خلو)`
    Disjunction {
        kind: DisjunctionKind,
        branches: Vec<Formula>,
        modality: Modality,
        span: Span,
    },
    /// Conjunction: `<A> و <B>`
    Conjunction {
        left: Box<Formula>,
        right: Box<Formula>,
        span: Span,
    },
    /// Negation: `ليس (<A>)` / `بطل <A>`
    Negation {
        inner: Box<Formula>,
        span: Span,
    },
    /// Explicit modal wrapper around a compound formula
    Modal {
        modality: Modality,
        inner: Box<Formula>,
        span: Span,
    },
    /// Exceptional (*استثنائية*): `لكن <A>`
    Exception {
        inner: Box<Formula>,
        span: Span,
    },
    /// Relation rule used inside a `تقييد` qualification (`قاعدة علاقة (تعدّي): [علاقة]`)
    RelationRuleFormula {
        property: RelationProperty,
        relation: Term,
        target_relation: Option<Term>,
        span: Span,
    },
}

impl Formula {
    pub fn span(&self) -> Span {
        match self {
            Formula::Categorical { span, .. }
            | Formula::Singular { span, .. }
            | Formula::RelationalSingular { span, .. }
            | Formula::Existential { span, .. }
            | Formula::Unique { span, .. }
            | Formula::DistinctEntities { span, .. }
            | Formula::UniversalConditional { span, .. }
            | Formula::RelationalImplication { span, .. }
            | Formula::Conditional { span, .. }
            | Formula::Disjunction { span, .. }
            | Formula::Conjunction { span, .. }
            | Formula::Negation { span, .. }
            | Formula::Modal { span, .. }
            | Formula::Exception { span, .. }
            | Formula::RelationRuleFormula { span, .. } => *span,
        }
    }
}

/// *Adab al-Bahth wal-Munazara* (*Hashiya*) directives.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum DirectiveKind {
    /// `تحقيق [المسألة]`
    Tahqiq { target: Term },
    /// `منع [المقدمة] (عن [الدعوى])?`
    Man {
        premise: Term,
        claim: Option<Term>,
    },
    /// `نقض [المسألة/الدعوى]`
    Naqd { target: Term },
    /// `فحص الاتساق`
    FahsItisaq,
    /// `فحص المصادرة (على [الدعوى])?`
    FahsMusadara { claim: Option<Term> },
    /// `تقييد [المقدمة] بـ: <Formula>`
    Taqyid {
        premise: Term,
        qualification: Formula,
        claim: Option<Term>,
    },
}
