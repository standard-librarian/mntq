module

import Mathlib.Tactic.Tauto

/-!
# `Razi.Core` — Verified Post-Classical *Shamsiyya* & Fakhr al-Din al-Razi Kernel

Zero `sorry`, zero custom global `axiom`s, Lean 4.38 `module`-clean (zero warnings).

Supports:
- Parameterized alethic Kripke frames (`K`, `T`, `K4`, `S4`, `S5`) via explicit `acc : World → World → Prop`
- Distinct temporal/perpetual accessibility `temp : World → World → Prop` for Avicennan *Da'ima* (`دائماً`)
- Soundness proofs for modal laws (`K`, `T`, `4`, `5`, `الضرورة تستلزم الدوام`), separation theorems
  (`دائماً ⊬ بالضرورة`, `K ⊬ T`), all four syllogistic figures (*الأشكال الأربعة*),
  *Istithna'*, *Sabr wa Taqsim*, *Qiyas al-Khulf*, and relational *Qiyas al-Musawah*.
-/

@[expose] public section

namespace Razi.Core

/-- A parameterized bimodal Kripke frame separating alethic accessibility (`acc`, for `بالضرورة`/`بالإمكان`)
    from temporal/state accessibility (`temp`, reflexive & transitive preorder for `دائماً`). -/
structure KripkeFrame where
  World : Type
  Entity : Type
  w0 : World
  nonempty_entity : Nonempty Entity
  acc : World → World → Prop
  temp : World → World → Prop
  temp_refl : ∀ w, temp w w
  temp_trans : ∀ w1 w2 w3, temp w1 w2 → temp w2 w3 → temp w1 w3

/-! ## Parameterized Alethic Frame Classes (`K`, `T`, `K4`, `S4`, `S5`) -/

/-- Frame class `T`: reflexive alethic accessibility + `temp ⊆ acc`. -/
structure FrameT (F : KripkeFrame) : Prop where
  acc_refl : ∀ w, F.acc w w
  temp_sub_acc : ∀ w1 w2, F.temp w1 w2 → F.acc w1 w2

/-- Frame class `K4`: transitive alethic accessibility. -/
structure FrameK4 (F : KripkeFrame) : Prop where
  acc_trans : ∀ w1 w2 w3, F.acc w1 w2 → F.acc w2 w3 → F.acc w1 w3

/-- Frame class `S4`: reflexive and transitive alethic accessibility + `temp ⊆ acc`. -/
structure FrameS4 (F : KripkeFrame) : Prop where
  acc_refl : ∀ w, F.acc w w
  acc_trans : ∀ w1 w2 w3, F.acc w1 w2 → F.acc w2 w3 → F.acc w1 w3
  temp_sub_acc : ∀ w1 w2, F.temp w1 w2 → F.acc w1 w2

/-- Frame class `S5`: universal alethic accessibility (Avicennan–Razi metaphysical necessity). -/
structure FrameS5 (F : KripkeFrame) : Prop where
  acc_univ : ∀ w1 w2, F.acc w1 w2

theorem FrameS5.toFrameS4 {F : KripkeFrame} (h : FrameS5 F) : FrameS4 F where
  acc_refl := fun w => h.acc_univ w w
  acc_trans := fun w1 _ w3 _ _ => h.acc_univ w1 w3
  temp_sub_acc := fun w1 w2 _ => h.acc_univ w1 w2

theorem FrameS4.toFrameT {F : KripkeFrame} (h : FrameS4 F) : FrameT F where
  acc_refl := h.acc_refl
  temp_sub_acc := h.temp_sub_acc

/-- A world-indexed proposition over a Kripke frame. -/
abbrev ModalProp (F : KripkeFrame) := F.World → Prop

/-- Unary concept / predicate (*محمول / مفهوم*) indexed by world and entity. -/
abbrev Concept (F : KripkeFrame) := F.World → F.Entity → Prop

/-- Binary relation (*نسبة إضافية*) indexed by world and entity pair. -/
abbrev Relation (F : KripkeFrame) := F.World → F.Entity → F.Entity → Prop

/-! ## Avicennan–Shamsiyya Modal Operators (*الموجهات*) -/

/-- `بالضرورة` (`□`) evaluated at world `w`: holds in all `acc`-accessible worlds. -/
def NecessaryAt (F : KripkeFrame) (w : F.World) (φ : ModalProp F) : Prop :=
  ∀ w' : F.World, F.acc w w' → φ w'

/-- `بالضرورة` (`□`) evaluated at the actual world `w0` (S5-equivalent to universal `∀ w, φ w`). -/
def Necessary {F : KripkeFrame} (φ : ModalProp F) : Prop :=
  ∀ w : F.World, F.acc F.w0 w → φ w

/-- `دائماً` evaluated at world `w`: holds across all temporal/state-accessible worlds (`temp`). -/
def PerpetualAt (F : KripkeFrame) (w : F.World) (φ : ModalProp F) : Prop :=
  ∀ w' : F.World, F.temp w w' → φ w'

/-- `دائماً` evaluated at the actual world `w0`. -/
def Perpetual {F : KripkeFrame} (φ : ModalProp F) : Prop :=
  ∀ w : F.World, F.temp F.w0 w → φ w

/-- `بالإمكان العام` (`◇`) evaluated at world `w`. -/
def GeneralPossibleAt (F : KripkeFrame) (w : F.World) (φ : ModalProp F) : Prop :=
  ∃ w' : F.World, F.acc w w' ∧ φ w'

/-- `بالإمكان العام` (`◇`) at `w0`. -/
def GeneralPossible {F : KripkeFrame} (φ : ModalProp F) : Prop :=
  ∃ w : F.World, F.acc F.w0 w ∧ φ w

/-- `بالإمكان الخاص` (`◇φ ∧ ◇¬φ`): Avicennan two-sided contingency at `w0`. -/
def SpecialPossible {F : KripkeFrame} (φ : ModalProp F) : Prop :=
  (∃ w : F.World, F.acc F.w0 w ∧ φ w) ∧ (∃ w : F.World, F.acc F.w0 w ∧ ¬ φ w)

/-- `بالفعل`: holds in the actual world `w0`. -/
def Actual {F : KripkeFrame} (φ : ModalProp F) : Prop :=
  φ F.w0

/-- `بالامتناع` (`□¬φ`): impossible in every `acc`-accessible world. -/
def Impossible {F : KripkeFrame} (φ : ModalProp F) : Prop :=
  ∀ w : F.World, F.acc F.w0 w → ¬ φ w

/-! ## Soundness of Parameterized Modal Laws & Separation Theorems -/

/-- Axiom K: holds in ALL normal frames (`K`, `T`, `K4`, `S4`, `S5`). -/
theorem axiom_K {F : KripkeFrame} {w : F.World} {φ ψ : ModalProp F}
    (himp : NecessaryAt F w (fun w' => φ w' → ψ w')) (hφ : NecessaryAt F w φ) :
    NecessaryAt F w ψ :=
  fun w' hacc => himp w' hacc (hφ w' hacc)

/-- Axiom T: Necessity entails actuality (`الضرورة تستلزم الفعل`) in reflexive frames (`T`, `S4`, `S5`). -/
theorem necessary_to_actual {F : KripkeFrame} (hT : FrameT F) {φ : ModalProp F}
    (h : Necessary φ) : Actual φ :=
  h F.w0 (hT.acc_refl F.w0)

/-- Axiom 4: Positive introspection (`□φ → □□φ`) in transitive frames (`K4`, `S4`, `S5`). -/
theorem axiom_4 {F : KripkeFrame} (h4 : FrameK4 F) {w : F.World} {φ : ModalProp F}
    (h : NecessaryAt F w φ) : NecessaryAt F w (fun w' => NecessaryAt F w' φ) :=
  fun w1 h1 w2 h2 => h w2 (h4.acc_trans w w1 w2 h1 h2)

/-- Axiom 5: Negative introspection (`◇φ → □◇φ`) in S5 frames. -/
theorem axiom_5 {F : KripkeFrame} (h5 : FrameS5 F) {w : F.World} {φ : ModalProp F}
    (h : GeneralPossibleAt F w φ) : NecessaryAt F w (fun w' => GeneralPossibleAt F w' φ) := by
  obtain ⟨w1, _, hφ⟩ := h
  exact fun w' _ => ⟨w1, h5.acc_univ w' w1, hφ⟩

/-- Avicennan–Shamsiyya law: Necessity entails Perpetuity (`الضرورة تستلزم الدوام`) in `T`/`S4`/`S5`. -/
theorem necessary_to_perpetual {F : KripkeFrame} (hT : FrameT F) {φ : ModalProp F}
    (h : Necessary φ) : Perpetual φ :=
  fun w htemp => h w (hT.temp_sub_acc F.w0 w htemp)

/-- Perpetuity entails Actuality (`الدوام يستلزم الفعل`) in every frame. -/
theorem perpetual_to_actual {F : KripkeFrame} {φ : ModalProp F}
    (h : Perpetual φ) : Actual φ :=
  h F.w0 (F.temp_refl F.w0)

/-- Actuality entails general possibility (`الفعل يستلزم الإمكان العام`) in reflexive frames. -/
theorem actual_to_general_possible {F : KripkeFrame} (hT : FrameT F) {φ : ModalProp F}
    (h : Actual φ) : GeneralPossible φ :=
  ⟨F.w0, hT.acc_refl F.w0, h⟩

/-- Two-sided contingency entails general possibility (`الإمكان الخاص أخص من العام`). -/
theorem special_to_general_possible {F : KripkeFrame} {φ : ModalProp F}
    (h : SpecialPossible φ) : GeneralPossible φ :=
  h.1

/-- Two-sided contingency rules out necessity (`الممكن الخاص ليس بواجب`). -/
theorem special_possible_not_necessary {F : KripkeFrame} {φ : ModalProp F}
    (h : SpecialPossible φ) : ¬ Necessary φ := by
  intro hnec
  obtain ⟨w, hacc, hnot⟩ := h.2
  exact hnot (hnec w hacc)

/-- Two-sided contingency rules out impossibility (`الممكن الخاص ليس بممتنع`). -/
theorem special_possible_not_impossible {F : KripkeFrame} {φ : ModalProp F}
    (h : SpecialPossible φ) : ¬ Impossible φ := by
  intro himp
  obtain ⟨w, hacc, hpos⟩ := h.1
  exact himp w hacc hpos

/-- Finite-frame helper constructor with explicit decidable `acc` and `temp` matrices. -/
def finiteFrame (W E : Nat) (hW : 0 < W) (hE : 0 < E)
    (accB : Fin W → Fin W → Bool) (tempB : Fin W → Fin W → Bool)
    (hTempRefl : ∀ w, tempB w w = true)
    (hTempTrans : ∀ w1 w2 w3, tempB w1 w2 = true → tempB w2 w3 = true → tempB w1 w3 = true) :
    KripkeFrame where
  World := Fin W
  Entity := Fin E
  w0 := ⟨0, hW⟩
  nonempty_entity := ⟨⟨0, hE⟩⟩
  acc := fun w1 w2 => accB w1 w2 = true
  temp := fun w1 w2 => tempB w1 w2 = true
  temp_refl := hTempRefl
  temp_trans := hTempTrans

/-- Separation Theorem 1 (*al-Shamsiyya*): Perpetuity (`دائماً`) does NOT entail Necessity (`بالضرورة`),
    even in an S5 alethic frame! -/
theorem perpetual_not_entails_necessary :
    ∃ (F : KripkeFrame) (_ : FrameS5 F) (φ : ModalProp F), Perpetual φ ∧ ¬ Necessary φ := by
  let F := finiteFrame 2 1 (by decide) (by decide)
    (fun _ _ => true)
    (fun w1 w2 => w1.val == w2.val)
    (by decide) (by decide)
  refine ⟨F, ⟨fun _ _ => rfl⟩, fun w => w.val = 0, ?_, ?_⟩
  · intro w hw
    dsimp [F, finiteFrame] at hw
    simp only [beq_iff_eq] at hw
    exact hw.symm
  · intro hnec
    have h1 : (⟨1, by decide⟩ : Fin 2).val = 0 := hnec ⟨1, by decide⟩ rfl
    exact absurd h1 (by decide)

/-- Separation Theorem 2: In modal logic `K`, `Necessary φ` does NOT entail `Actual φ` (`K ⊬ T`). -/
theorem frame_K_not_entails_T :
    ∃ (F : KripkeFrame) (φ : ModalProp F), Necessary φ ∧ ¬ Actual φ := by
  let F := finiteFrame 1 1 (by decide) (by decide)
    (fun _ _ => false)
    (fun _ _ => true)
    (by decide) (by decide)
  refine ⟨F, fun _ => False, ?_, ?_⟩
  · intro _ hacc
    dsimp [F, finiteFrame] at hacc
    exact Bool.noConfusion hacc
  · intro hact
    exact hact

/-! ## Classical Disjunctives (*الشرطيات المنفصلة*) & Categoricals (*القضايا الحملية الأربع*) -/

def DisjHaqiqiyya (p q : Prop) : Prop := (p ∨ q) ∧ ¬ (p ∧ q)
def DisjManiatJam (p q : Prop) : Prop := ¬ (p ∧ q)
def DisjManiatKhuluw (p q : Prop) : Prop := p ∨ q

def CatA {α : Type} (S P : α → Prop) : Prop := ∀ x, S x → P x
def CatE {α : Type} (S P : α → Prop) : Prop := ∀ x, S x → ¬ P x
def CatI {α : Type} (S P : α → Prop) : Prop := ∃ x, S x ∧ P x
def CatO {α : Type} (S P : α → Prop) : Prop := ∃ x, S x ∧ ¬ P x

/-! ## The Four Figures & Productive Syllogistic Moods (*الأشكال الأربعة والضروب المنتجة*) -/

theorem fig1_barbara {α : Type} {S M P : α → Prop}
    (hMinor : CatA S M) (hMajor : CatA M P) : CatA S P :=
  fun x hx => hMajor x (hMinor x hx)

theorem fig1_celarent {α : Type} {S M P : α → Prop}
    (hMinor : CatA S M) (hMajor : CatE M P) : CatE S P :=
  fun x hx => hMajor x (hMinor x hx)

theorem fig1_darii {α : Type} {S M P : α → Prop}
    (hMinor : CatI S M) (hMajor : CatA M P) : CatI S P := by
  obtain ⟨x, hs, hm⟩ := hMinor
  exact ⟨x, hs, hMajor x hm⟩

theorem fig1_ferio {α : Type} {S M P : α → Prop}
    (hMinor : CatI S M) (hMajor : CatE M P) : CatO S P := by
  obtain ⟨x, hs, hm⟩ := hMinor
  exact ⟨x, hs, hMajor x hm⟩

theorem fig2_cesare {α : Type} {S M P : α → Prop}
    (hMajor : CatE P M) (hMinor : CatA S M) : CatE S P :=
  fun x hs hp => hMajor x hp (hMinor x hs)

theorem fig2_camestres {α : Type} {S M P : α → Prop}
    (hMajor : CatA P M) (hMinor : CatE S M) : CatE S P :=
  fun x hs hp => hMinor x hs (hMajor x hp)

theorem fig2_festino {α : Type} {S M P : α → Prop}
    (hMajor : CatE P M) (hMinor : CatI S M) : CatO S P := by
  obtain ⟨x, hs, hm⟩ := hMinor
  exact ⟨x, hs, fun hp => hMajor x hp hm⟩

theorem fig2_baroco {α : Type} {S M P : α → Prop}
    (hMajor : CatA P M) (hMinor : CatO S M) : CatO S P := by
  obtain ⟨x, hs, hnm⟩ := hMinor
  exact ⟨x, hs, fun hp => hnm (hMajor x hp)⟩

theorem fig3_datisi {α : Type} {S M P : α → Prop}
    (hMajor : CatA M P) (hMinor : CatI M S) : CatI S P := by
  obtain ⟨x, hm, hs⟩ := hMinor
  exact ⟨x, hs, hMajor x hm⟩

theorem fig3_disamis {α : Type} {S M P : α → Prop}
    (hMajor : CatI M P) (hMinor : CatA M S) : CatI S P := by
  obtain ⟨x, hm, hp⟩ := hMajor
  exact ⟨x, hMinor x hm, hp⟩

theorem fig3_bocardo {α : Type} {S M P : α → Prop}
    (hMajor : CatO M P) (hMinor : CatA M S) : CatO S P := by
  obtain ⟨x, hm, hnp⟩ := hMajor
  exact ⟨x, hMinor x hm, hnp⟩

theorem fig3_ferison {α : Type} {S M P : α → Prop}
    (hMajor : CatE M P) (hMinor : CatI M S) : CatO S P := by
  obtain ⟨x, hm, hs⟩ := hMinor
  exact ⟨x, hs, hMajor x hm⟩

theorem fig4_camenes {α : Type} {S M P : α → Prop}
    (hMajor : CatA P M) (hMinor : CatE M S) : CatE S P :=
  fun x hs hp => hMinor x (hMajor x hp) hs

theorem fig4_dimaris {α : Type} {S M P : α → Prop}
    (hMajor : CatI P M) (hMinor : CatA M S) : CatI S P := by
  obtain ⟨x, hp, hm⟩ := hMajor
  exact ⟨x, hMinor x hm, hp⟩

theorem fig4_fresison {α : Type} {S M P : α → Prop}
    (hMajor : CatE P M) (hMinor : CatI M S) : CatO S P := by
  obtain ⟨x, hm, hs⟩ := hMinor
  exact ⟨x, hs, fun hp => hMajor x hp hm⟩

/-! ## Exceptional Syllogisms (*القياس الاستثنائي*), *Sabr wa Taqsim*, *Qiyas al-Khulf*, & *Qiyas al-Musawah* -/

theorem istithna_modus_ponens {p q : Prop} (hImp : p → q) (hp : p) : q := hImp hp

theorem istithna_modus_tollens {p q : Prop} (hImp : p → q) (hnq : ¬ q) : ¬ p :=
  fun hp => hnq (hImp hp)

theorem sabr_wa_taqsim_left {p q : Prop} (hDisj : p ∨ q) (hRefute : ¬ p) : q :=
  hDisj.resolve_left hRefute

theorem sabr_wa_taqsim_right {p q : Prop} (hDisj : p ∨ q) (hRefute : ¬ q) : p :=
  hDisj.resolve_right hRefute

theorem haqiqiyya_elim_pos {p q : Prop} (h : DisjHaqiqiyya p q) (hp : p) : ¬ q :=
  fun hq => h.2 ⟨hp, hq⟩

theorem qiyas_al_khulf {p : Prop} (hAbsurd : ¬ p → False) : p :=
  Classical.byContradiction hAbsurd

theorem qiyas_al_musawah {α : Type} {R : α → α → Prop}
    (hTrans : ∀ a b c, R a b → R b c → R a c)
    {x y z : α} (hxy : R x y) (hyz : R y z) : R x z :=
  hTrans x y z hxy hyz

end Razi.Core

end
