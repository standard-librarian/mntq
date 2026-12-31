import Mathlib.Tactic.Tauto
import Mathlib.Data.Fin.Basic

/-!
# `Razi.Core` — Verified Post-Classical *Shamsiyya* & Fakhr al-Din al-Razi Kernel

Zero `sorry`, zero custom global `axiom`s.
Proves the soundness of Avicennan–Shamsiyya modal operators, the four syllogistic
figures (*الأشكال الأربعة والضروب المنتجة*), conditional Modus Ponens/Tollens
(*الاستثنائية*), disjunctive elimination (*السبر والتقسيم*), *Qiyas al-Khulf*
(reductio ad absurdum), and relational *Qiyas al-Musawah*.

Epistemic Charter:
All theorems here verify **formal logical validity** relative to explicit Kripke
models and explicit hypotheses; they never assert metaphysical or theological
premises unconditionally.
-/

namespace Razi.Core

/-- A Kripke frame with an actual world `w0` and non-empty entity domain.
    Uses S5 metaphysical accessibility (universal over accessible worlds in the frame). -/
structure KripkeFrame where
  World : Type
  Entity : Type
  w0 : World
  nonempty_entity : Nonempty Entity

/-- A world-indexed proposition over a Kripke frame. -/
abbrev ModalProp (F : KripkeFrame) := F.World → Prop

/-- Unary concept / predicate (*محمول / مفهوم*) indexed by world and entity. -/
abbrev Concept (F : KripkeFrame) := F.World → F.Entity → Prop

/-- Binary relation (*نسبة إضافية*) indexed by world and entity pair. -/
abbrev Relation (F : KripkeFrame) := F.World → F.Entity → F.Entity → Prop

/-! ## Avicennan–Shamsiyya Modal Operators (*الموجهات*) -/

/-- `بالضرورة` (`□`): holds across all accessible worlds. -/
def Necessary {F : KripkeFrame} (φ : ModalProp F) : Prop :=
  ∀ w : F.World, φ w

/-- `دائماً`: perpetual across all accessible worlds/states. -/
def Perpetual {F : KripkeFrame} (φ : ModalProp F) : Prop :=
  ∀ w : F.World, φ w

/-- `بالإمكان العام` (`◇`): holds in at least one accessible world. -/
def GeneralPossible {F : KripkeFrame} (φ : ModalProp F) : Prop :=
  ∃ w : F.World, φ w

/-- `بالإمكان الخاص` (`◇φ ∧ ◇¬φ`): Avicennan two-sided contingency. -/
def SpecialPossible {F : KripkeFrame} (φ : ModalProp F) : Prop :=
  (∃ w : F.World, φ w) ∧ (∃ w : F.World, ¬ φ w)

/-- `بالفعل`: holds in the actual world `w0`. -/
def Actual {F : KripkeFrame} (φ : ModalProp F) : Prop :=
  φ F.w0

/-- `بالامتناع` (`□¬φ`): impossible in every accessible world. -/
def Impossible {F : KripkeFrame} (φ : ModalProp F) : Prop :=
  ∀ w : F.World, ¬ φ w

/-! ## Soundness of Avicennan Modal Laws -/

/-- Axiom T: Necessity entails actuality (`الضرورة تستلزم الفعل`). -/
theorem necessary_to_actual {F : KripkeFrame} {φ : ModalProp F}
    (h : Necessary φ) : Actual φ :=
  h F.w0

/-- Actuality entails general possibility (`الفعل يستلزم الإمكان العام`). -/
theorem actual_to_general_possible {F : KripkeFrame} {φ : ModalProp F}
    (h : Actual φ) : GeneralPossible φ :=
  ⟨F.w0, h⟩

/-- Two-sided contingency entails general possibility (`الإمكان الخاص أخص من العام`). -/
theorem special_to_general_possible {F : KripkeFrame} {φ : ModalProp F}
    (h : SpecialPossible φ) : GeneralPossible φ :=
  h.1

/-- Two-sided contingency rules out necessity (`الممكن الخاص ليس بواجب`). -/
theorem special_possible_not_necessary {F : KripkeFrame} {φ : ModalProp F}
    (h : SpecialPossible φ) : ¬ Necessary φ := by
  intro hnec
  obtain ⟨w, hnot⟩ := h.2
  exact hnot (hnec w)

/-- Two-sided contingency rules out impossibility (`الممكن الخاص ليس بممتنع`). -/
theorem special_possible_not_impossible {F : KripkeFrame} {φ : ModalProp F}
    (h : SpecialPossible φ) : ¬ Impossible φ := by
  intro himp
  obtain ⟨w, hpos⟩ := h.1
  exact himp w hpos

/-- Modal Distribution (Axiom K). -/
theorem necessary_modus_ponens {F : KripkeFrame} {φ ψ : ModalProp F}
    (himp : Necessary (fun w => φ w → ψ w)) (hφ : Necessary φ) : Necessary ψ :=
  fun w => himp w (hφ w)

/-! ## Classical Disjunctives (*الشرطيات المنفصلة*) -/

/-- `منفصلة حقيقية` (Exclusive disjunction: cannot both hold, cannot both fail). -/
def DisjHaqiqiyya (p q : Prop) : Prop :=
  (p ∨ q) ∧ ¬ (p ∧ q)

/-- `مانعة جمع` (Incompatibility: cannot both hold). -/
def DisjManiatJam (p q : Prop) : Prop :=
  ¬ (p ∧ q)

/-- `مانعة خلو` (Exhaustive disjunction: cannot both fail). -/
def DisjManiatKhuluw (p q : Prop) : Prop :=
  p ∨ q

/-! ## Classical Categoricals (*القضايا الحملية الأربع*) -/

def CatA {α : Type} (S P : α → Prop) : Prop := ∀ x, S x → P x
def CatE {α : Type} (S P : α → Prop) : Prop := ∀ x, S x → ¬ P x
def CatI {α : Type} (S P : α → Prop) : Prop := ∃ x, S x ∧ P x
def CatO {α : Type} (S P : α → Prop) : Prop := ∃ x, S x ∧ ¬ P x

/-! ## The Four Figures & Productive Syllogistic Moods (*الأشكال الأربعة والضروب المنتجة*) -/

/-- Figure 1 — Barbara (الضرب الأول من الشكل الأول): كل S هو M، وكل M هو P ⊢ كل S هو P. -/
theorem fig1_barbara {α : Type} {S M P : α → Prop}
    (hMinor : CatA S M) (hMajor : CatA M P) : CatA S P :=
  fun x hx => hMajor x (hMinor x hx)

/-- Figure 1 — Celarent (الضرب الثاني من الشكل الأول): كل S هو M، ولا شيء من M هو P ⊢ لا شيء من S هو P. -/
theorem fig1_celarent {α : Type} {S M P : α → Prop}
    (hMinor : CatA S M) (hMajor : CatE M P) : CatE S P :=
  fun x hx => hMajor x (hMinor x hx)

/-- Figure 1 — Darii (الضرب الثالث من الشكل الأول): بعض S هو M، وكل M هو P ⊢ بعض S هو P. -/
theorem fig1_darii {α : Type} {S M P : α → Prop}
    (hMinor : CatI S M) (hMajor : CatA M P) : CatI S P := by
  obtain ⟨x, hs, hm⟩ := hMinor
  exact ⟨x, hs, hMajor x hm⟩

/-- Figure 1 — Ferio (الضرب الرابع من الشكل الأول): بعض S هو M، ولا شيء من M هو P ⊢ ليس بعض S هو P. -/
theorem fig1_ferio {α : Type} {S M P : α → Prop}
    (hMinor : CatI S M) (hMajor : CatE M P) : CatO S P := by
  obtain ⟨x, hs, hm⟩ := hMinor
  exact ⟨x, hs, hMajor x hm⟩

/-- Figure 2 — Cesare (الضرب الأول من الشكل الثاني): لا شيء من P هو M، وكل S هو M ⊢ لا شيء من S هو P. -/
theorem fig2_cesare {α : Type} {S M P : α → Prop}
    (hMajor : CatE P M) (hMinor : CatA S M) : CatE S P :=
  fun x hs hp => hMajor x hp (hMinor x hs)

/-- Figure 2 — Camestres (الضرب الثاني من الشكل الثاني): كل P هو M، ولا شيء من S هو M ⊢ لا شيء من S هو P. -/
theorem fig2_camestres {α : Type} {S M P : α → Prop}
    (hMajor : CatA P M) (hMinor : CatE S M) : CatE S P :=
  fun x hs hp => hMinor x hs (hMajor x hp)

/-- Figure 2 — Festino (الضرب الثالث من الشكل الثاني): لا شيء من P هو M، وبعض S هو M ⊢ ليس بعض S هو P. -/
theorem fig2_festino {α : Type} {S M P : α → Prop}
    (hMajor : CatE P M) (hMinor : CatI S M) : CatO S P := by
  obtain ⟨x, hs, hm⟩ := hMinor
  exact ⟨x, hs, fun hp => hMajor x hp hm⟩

/-- Figure 2 — Baroco (الضرب الرابع من الشكل الثاني): كل P هو M، وليس بعض S هو M ⊢ ليس بعض S هو P. -/
theorem fig2_baroco {α : Type} {S M P : α → Prop}
    (hMajor : CatA P M) (hMinor : CatO S M) : CatO S P := by
  obtain ⟨x, hs, hnm⟩ := hMinor
  exact ⟨x, hs, fun hp => hnm (hMajor x hp)⟩

/-- Figure 3 — Datisi (الضرب الثالث من الشكل الثالث): كل M هو P، وبعض M هو S ⊢ بعض S هو P. -/
theorem fig3_datisi {α : Type} {S M P : α → Prop}
    (hMajor : CatA M P) (hMinor : CatI M S) : CatI S P := by
  obtain ⟨x, hm, hs⟩ := hMinor
  exact ⟨x, hs, hMajor x hm⟩

/-- Figure 3 — Disamis (الضرب الرابع من الشكل الثالث): بعض M هو P، وكل M هو S ⊢ بعض S هو P. -/
theorem fig3_disamis {α : Type} {S M P : α → Prop}
    (hMajor : CatI M P) (hMinor : CatA M S) : CatI S P := by
  obtain ⟨x, hm, hp⟩ := hMajor
  exact ⟨x, hMinor x hm, hp⟩

/-- Figure 3 — Bocardo (الضرب الخامس من الشكل الثالث): ليس بعض M هو P، وكل M هو S ⊢ ليس بعض S هو P. -/
theorem fig3_bocardo {α : Type} {S M P : α → Prop}
    (hMajor : CatO M P) (hMinor : CatA M S) : CatO S P := by
  obtain ⟨x, hm, hnp⟩ := hMajor
  exact ⟨x, hMinor x hm, hnp⟩

/-- Figure 3 — Ferison (الضرب السادس من الشكل الثالث): لا شيء من M هو P، وبعض M هو S ⊢ ليس بعض S هو P. -/
theorem fig3_ferison {α : Type} {S M P : α → Prop}
    (hMajor : CatE M P) (hMinor : CatI M S) : CatO S P := by
  obtain ⟨x, hm, hs⟩ := hMinor
  exact ⟨x, hs, hMajor x hm⟩

/-- Figure 4 — Camenes (الضرب الثاني من الشكل الرابع): كل P هو M، ولا شيء من M هو S ⊢ لا شيء من S هو P. -/
theorem fig4_camenes {α : Type} {S M P : α → Prop}
    (hMajor : CatA P M) (hMinor : CatE M S) : CatE S P :=
  fun x hs hp => hMinor x (hMajor x hp) hs

/-- Figure 4 — Dimaris (الضرب الثالث من الشكل الرابع): بعض P هو M، وكل M هو S ⊢ بعض S هو P. -/
theorem fig4_dimaris {α : Type} {S M P : α → Prop}
    (hMajor : CatI P M) (hMinor : CatA M S) : CatI S P := by
  obtain ⟨x, hp, hm⟩ := hMajor
  exact ⟨x, hMinor x hm, hp⟩

/-- Figure 4 — Fresison (الضرب الخامس من الشكل الرابع): لا شيء من P هو M، وبعض M هو S ⊢ ليس بعض S هو P. -/
theorem fig4_fresison {α : Type} {S M P : α → Prop}
    (hMajor : CatE P M) (hMinor : CatI M S) : CatO S P := by
  obtain ⟨x, hm, hs⟩ := hMinor
  exact ⟨x, hs, fun hp => hMajor x hp hm⟩

/-! ## Exceptional Syllogisms (*القياس الاستثنائي*), *Sabr wa Taqsim*, *Qiyas al-Khulf*, & *Qiyas al-Musawah* -/

/-- Modus Ponens (*وضع المقدم ينتج وضع التالي*). -/
theorem istithna_modus_ponens {p q : Prop} (hImp : p → q) (hp : p) : q :=
  hImp hp

/-- Modus Tollens (*رفع التالي ينتج رفع المقدم*). -/
theorem istithna_modus_tollens {p q : Prop} (hImp : p → q) (hnq : ¬ q) : ¬ p :=
  fun hp => hnq (hImp hp)

/-- *Sabr wa Taqsim* (*السبر والتقسيم*): disjunctive elimination (left refuted). -/
theorem sabr_wa_taqsim_left {p q : Prop} (hDisj : p ∨ q) (hRefute : ¬ p) : q :=
  hDisj.resolve_left hRefute

/-- *Sabr wa Taqsim* (*السبر والتقسيم*): disjunctive elimination (right refuted). -/
theorem sabr_wa_taqsim_right {p q : Prop} (hDisj : p ∨ q) (hRefute : ¬ q) : p :=
  hDisj.resolve_right hRefute

/-- Exclusive disjunctive elimination (*الاستثناء من المنفصلة الحقيقية* — affirming one refutes the other). -/
theorem haqiqiyya_elim_pos {p q : Prop} (h : DisjHaqiqiyya p q) (hp : p) : ¬ q :=
  fun hq => h.2 ⟨hp, hq⟩

/-- *Qiyas al-Khulf* (*قياس الخلف* — Reductio ad Absurdum). -/
theorem qiyas_al_khulf {p : Prop} (hAbsurd : ¬ p → False) : p :=
  Classical.byContradiction hAbsurd

/-- *Qiyas al-Musawah* (*قياس المساواة* — Post-Classical Relational Transitivity). -/
theorem qiyas_al_musawah {α : Type} {R : α → α → Prop}
    (hTrans : ∀ a b c, R a b → R b c → R a c)
    {x y z : α} (hxy : R x y) (hyz : R y z) : R x z :=
  hTrans x y z hxy hyz

/-- Finite-frame helper constructor for verified Z3 consistency & countermodel witnesses. -/
def finiteFrame (W E : Nat) (hW : 0 < W) (hE : 0 < E) : KripkeFrame where
  World := Fin W
  Entity := Fin E
  w0 := ⟨0, hW⟩
  nonempty_entity := ⟨⟨0, hE⟩⟩

end Razi.Core
