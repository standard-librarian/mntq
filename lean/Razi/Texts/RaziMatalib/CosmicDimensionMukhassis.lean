module

public import Razi.Core
import Razi.Tactic
import Mathlib.Tactic.Tauto
import Aesop

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false

@[expose] public section

open Razi.Core

/-!
# `Razi.Texts.RaziMatalib.CosmicDimensionMukhassis`

- **الكتاب:** المطالب العالية من العلم الإلهي ( ج١ وج٤ : دليل التخصيص بالحيز والمقدار والفرق بين الفاعل المختار والعلة الموجبة )
- **المصنّف:** الإمام فخر الدين محمد بن عمر الرازي ( ت ٦٠٦ هـ )
- **المتن:** اختصاص كرة العالم بحيز معين وإثبات الفاعل المختار
- **الإطار الموجه:** `S5` (إطار S5 (الضرورة العقلية السينوية-الرازية))

**Epistemic Notice:** Formal validity verified relative to explicit premise hypotheses and modal frame assumptions below. Zero `sorry`, zero custom global `axiom`s.
-/

namespace Razi.Texts.RaziMatalib.CosmicDimensionMukhassis

structure Model (F : KripkeFrame) where
  /-- ذات: اختصاص كرة العالم -/
  e_0 : F.Entity
  /-- مفهوم: ممكن التفاوت -/
  P_0 : Concept F
  /-- مفهوم: متحقق بجزء معين -/
  P_1 : Concept F
  /-- مفهوم: له مؤثر مخصّص -/
  P_2 : Concept F
  /-- مفهوم: معلول لعلة موجبة -/
  P_3 : Concept F
  /-- مفهوم: مخصّص بفاعل مختار -/
  P_4 : Concept F
  /-- مفهوم: دال على فاعل مختار -/
  P_5 : Concept F

/-- مقدمة: [جواز الاختصاص بالإمكان الخاص] (cosmic_dimension_mukhassis.mntq) -/
def premise_0 {F : KripkeFrame} (M : Model F) : Prop :=
  ((GeneralPossibleAt F F.w0 (fun (w_0 : F.World) => (M.P_0 w_0 M.e_0))) ∧ (GeneralPossibleAt F F.w0 (fun (w_1 : F.World) => (¬ (M.P_0 w_1 M.e_0)))))

/-- مقدمة: [وقوع الاختصاص بالفعل] (cosmic_dimension_mukhassis.mntq) -/
def premise_1 {F : KripkeFrame} (M : Model F) : Prop :=
  (Actual (F := F) (fun (w_0 : F.World) => (M.P_1 w_0 M.e_0)))

/-- مقدمة: [افتقار الاختصاص إلى مؤثر] (cosmic_dimension_mukhassis.mntq) -/
def premise_2 {F : KripkeFrame} (M : Model F) : Prop :=
  (Actual (F := F) (fun (w_0 : F.World) => (∀ x_0 : F.Entity, ((M.P_1 w_0 x_0) → (M.P_2 w_0 x_0)))))

/-- تقسيم: [حصر المؤثر في قسمين] (cosmic_dimension_mukhassis.mntq) -/
def premise_3 {F : KripkeFrame} (M : Model F) : Prop :=
  (NecessaryAt F F.w0 (fun (w_0 : F.World) => (∀ x_1 : F.Entity, ((M.P_2 w_0 x_1) → (((M.P_3 w_0 x_1) ∨ (M.P_4 w_0 x_1)) ∧ (¬ ((M.P_3 w_0 x_1) ∧ (M.P_4 w_0 x_1))))))))

/-- مقدمة: [بطلان العلة الموجبة] (cosmic_dimension_mukhassis.mntq) -/
def premise_4 {F : KripkeFrame} (M : Model F) : Prop :=
  (Actual (F := F) (fun (w_0 : F.World) => (∀ x_2 : F.Entity, ((M.P_0 w_0 x_2) → (¬ (M.P_3 w_0 x_2))))))

/-- مقدمة: [معلومية جواز التفاوت بالفعل] (cosmic_dimension_mukhassis.mntq) -/
def premise_5 {F : KripkeFrame} (M : Model F) : Prop :=
  (Actual (F := F) (fun (w_0 : F.World) => (M.P_0 w_0 M.e_0)))

/-- مقدمة: [ثبوت الفاعل المختار] (cosmic_dimension_mukhassis.mntq) -/
def premise_6 {F : KripkeFrame} (M : Model F) : Prop :=
  (Actual (F := F) (fun (w_0 : F.World) => (∀ x_3 : F.Entity, ((M.P_4 w_0 x_3) → (M.P_5 w_0 x_3)))))

/-- دعوى: [إثبات المخصّص المختار] (cosmic_dimension_mukhassis.mntq) -/
def claim_0 {F : KripkeFrame} (M : Model F) : Prop :=
  (Actual (F := F) (fun (w_0 : F.World) => (∃ x_4 : F.Entity, (M.P_5 w_0 x_4))))

def consistencyFrame : KripkeFrame :=
  finiteFrame 2 1 (by decide) (by decide)
    (fun w1 w2 => (w1.val == 0 && w2.val == 0) || (w1.val == 0 && w2.val == 1) || (w1.val == 1 && w2.val == 0) || (w1.val == 1 && w2.val == 1))
    (fun w1 w2 => (w1.val == 0 && w2.val == 0) || (w1.val == 0 && w2.val == 1) || (w1.val == 1 && w2.val == 0) || (w1.val == 1 && w2.val == 1))
    (by decide) (by decide)

def consistencyModel : Model consistencyFrame where
  e_0 := ⟨0, by decide⟩
  P_0 := fun w x => ((w.val == 0 && x.val == 0)) = true
  P_1 := fun w x => ((w.val == 0 && x.val == 0) || (w.val == 1 && x.val == 0)) = true
  P_2 := fun w x => ((w.val == 0 && x.val == 0) || (w.val == 1 && x.val == 0)) = true
  P_3 := fun w x => (false) = true
  P_4 := fun w x => ((w.val == 0 && x.val == 0) || (w.val == 1 && x.val == 0)) = true
  P_5 := fun w x => ((w.val == 0 && x.val == 0) || (w.val == 1 && x.val == 0)) = true

/-- بوابة الاتساق الإلزامية (فحص الاتساق): المقدمات متسقة ولها نموذج كريبكي منتهٍ متحقق في الإطار المحدد. -/
theorem premises_consistent :
    ∃ (F : KripkeFrame) (_ : FrameS5 F) (M : Model F), premise_0 M ∧ premise_1 M ∧ premise_2 M ∧ premise_3 M ∧ premise_4 M ∧ premise_5 M ∧ premise_6 M := by
  refine ⟨consistencyFrame, ⟨by dsimp [consistencyFrame, finiteFrame]; decide⟩, consistencyModel, ?_⟩
  simp only [consistencyModel, consistencyFrame, finiteFrame, premise_0, premise_1, premise_2, premise_3, premise_4, premise_5, premise_6, NecessaryAt, Necessary, PerpetualAt, Perpetual, GeneralPossibleAt, GeneralPossible, SpecialPossible, Actual, Impossible]
  repeat' apply And.intro
  all_goals decide

/-- إثبات اللزوم الصوري للدعوى [إثبات المخصّص المختار] بناءً على الإطار `S5` والمقدمات الصريحة المستعملة فقط. -/
theorem claim_0_valid {F : KripkeFrame} (M : Model F)
    (hFrame : FrameS5 F)
    (h_premise_1 : premise_1 M) -- [وقوع الاختصاص بالفعل]
    (h_premise_2 : premise_2 M) -- [افتقار الاختصاص إلى مؤثر]
    (h_premise_3 : premise_3 M) -- [حصر المؤثر في قسمين]
    (h_premise_4 : premise_4 M) -- [بطلان العلة الموجبة]
    (h_premise_5 : premise_5 M) -- [معلومية جواز التفاوت بالفعل]
    (h_premise_6 : premise_6 M) -- [ثبوت الفاعل المختار]
    : claim_0 M := by
  simp only [premise_1, premise_2, premise_3, premise_4, premise_5, premise_6, claim_0, NecessaryAt, Necessary, PerpetualAt, Perpetual, GeneralPossibleAt, GeneralPossible, SpecialPossible, Actual, Impossible] at *
  classical
  have _w0 : F.World := F.w0
  obtain ⟨_e0⟩ := F.nonempty_entity
  have _hTempRefl := F.temp_refl
  have _hTempTrans := F.temp_trans
  have _hAccUniv := hFrame.acc_univ
  simp only [_hAccUniv, true_imp_iff, true_and] at *
  let _ent_0 : F.Entity := M.e_0
  first
  | { grind }
  | { apply Classical.byContradiction; intro _h_neg; simp only [Classical.not_forall, not_exists, Classical.not_imp, Classical.not_not] at *; first | { grind } | { aesop; done } }
  | { repeat intro; razi_saturate; first | { razi_close_exists } | { grind } | { aesop; done } | { tauto } }
  | { intro _w; try have _hb_0 := h_premise_1 _w; try have _hb_1 := h_premise_2 _w; try have _hb_2 := h_premise_3 _w M.e_0; try have _hb_3 := h_premise_3 _w _e0; try have _hb_4 := h_premise_4 _w; try have _hb_5 := h_premise_5 _w; try have _hb_6 := h_premise_6 _w; try clear h_premise_1; try clear h_premise_2; try clear h_premise_3; try clear h_premise_4; try clear h_premise_5; try clear h_premise_6; first | { aesop; done } | { grind } | { simp_all; first | { aesop; done } | { grind } } | { tauto } }
  | { aesop; done }
  | { tauto }

def man_frame_3 : KripkeFrame :=
  finiteFrame 2 1 (by decide) (by decide)
    (fun w1 w2 => (w1.val == 0 && w2.val == 0) || (w1.val == 0 && w2.val == 1) || (w1.val == 1 && w2.val == 0) || (w1.val == 1 && w2.val == 1))
    (fun w1 w2 => (w1.val == 0 && w2.val == 0) || (w1.val == 0 && w2.val == 1) || (w1.val == 1 && w2.val == 0) || (w1.val == 1 && w2.val == 1))
    (by decide) (by decide)

def man_countermodel_3 : Model man_frame_3 where
  e_0 := ⟨0, by decide⟩
  P_0 := fun w x => ((w.val == 0 && x.val == 0)) = true
  P_1 := fun w x => ((w.val == 0 && x.val == 0) || (w.val == 1 && x.val == 0)) = true
  P_2 := fun w x => ((w.val == 0 && x.val == 0) || (w.val == 1 && x.val == 0)) = true
  P_3 := fun w x => ((w.val == 0 && x.val == 0) || (w.val == 1 && x.val == 0)) = true
  P_4 := fun w x => (false) = true
  P_5 := fun w x => (false) = true

/-- سند المنع على المقدمة [بطلان العلة الموجبة] عن الدعوى [إثبات المخصّص المختار]: نموذج كريبكي منتهٍ متحقق في نواة Lean 4. -/
theorem man_sanad_3 :
    ∃ (F : KripkeFrame) (_ : FrameS5 F) (M : Model F), (premise_0 M ∧ premise_1 M ∧ premise_2 M ∧ premise_3 M ∧ premise_5 M ∧ premise_6 M) ∧ ¬ claim_0 M := by
  refine ⟨man_frame_3, ⟨by dsimp [man_frame_3, finiteFrame]; decide⟩, man_countermodel_3, ?_⟩
  simp only [man_countermodel_3, man_frame_3, finiteFrame, premise_0, premise_1, premise_2, premise_3, premise_5, premise_6, claim_0, NecessaryAt, Necessary, PerpetualAt, Perpetual, GeneralPossibleAt, GeneralPossible, SpecialPossible, Actual, Impossible]
  repeat' apply And.intro
  all_goals decide

/-- قيد الحاشية (تقييد المقدمة [بطلان العلة الموجبة]) -/
def taqyid_premise_4 {F : KripkeFrame} (M : Model F) : Prop :=
  (Actual (F := F) (fun (w_0 : F.World) => (∀ x_5 : F.Entity, (((M.P_0 w_0 x_5) ∧ (M.P_1 w_0 x_5)) → (¬ (M.P_3 w_0 x_5))))))

def taqyid_frame_4 : KripkeFrame :=
  finiteFrame 2 1 (by decide) (by decide)
    (fun w1 w2 => (w1.val == 0 && w2.val == 0) || (w1.val == 0 && w2.val == 1) || (w1.val == 1 && w2.val == 0) || (w1.val == 1 && w2.val == 1))
    (fun w1 w2 => (w1.val == 0 && w2.val == 0) || (w1.val == 0 && w2.val == 1) || (w1.val == 1 && w2.val == 0) || (w1.val == 1 && w2.val == 1))
    (by decide) (by decide)

def taqyid_consistencyModel_4 : Model taqyid_frame_4 where
  e_0 := ⟨0, by decide⟩
  P_0 := fun w x => ((w.val == 0 && x.val == 0)) = true
  P_1 := fun w x => ((w.val == 0 && x.val == 0) || (w.val == 1 && x.val == 0)) = true
  P_2 := fun w x => ((w.val == 0 && x.val == 0) || (w.val == 1 && x.val == 0)) = true
  P_3 := fun w x => (false) = true
  P_4 := fun w x => ((w.val == 0 && x.val == 0) || (w.val == 1 && x.val == 0)) = true
  P_5 := fun w x => ((w.val == 0 && x.val == 0) || (w.val == 1 && x.val == 0)) = true

theorem taqyid_consistent_4 :
    ∃ (F : KripkeFrame) (_ : FrameS5 F) (M : Model F), premise_0 M ∧ premise_1 M ∧ premise_2 M ∧ premise_3 M ∧ premise_5 M ∧ premise_6 M ∧ taqyid_premise_4 M := by
  refine ⟨taqyid_frame_4, ⟨by dsimp [taqyid_frame_4, finiteFrame]; decide⟩, taqyid_consistencyModel_4, ?_⟩
  simp only [taqyid_consistencyModel_4, taqyid_frame_4, finiteFrame, premise_0, premise_1, premise_2, premise_3, premise_5, premise_6, taqyid_premise_4, NecessaryAt, Necessary, PerpetualAt, Perpetual, GeneralPossibleAt, GeneralPossible, SpecialPossible, Actual, Impossible]
  repeat' apply And.intro
  all_goals decide

/-- إثبات الدعوى [إثبات المخصّص المختار] بعد تقييد [بطلان العلة الموجبة]. -/
theorem taqyid_valid_4 {F : KripkeFrame} (M : Model F)
    (hFrame : FrameS5 F)
    (h_premise_1 : premise_1 M) -- [وقوع الاختصاص بالفعل]
    (h_premise_2 : premise_2 M) -- [افتقار الاختصاص إلى مؤثر]
    (h_premise_3 : premise_3 M) -- [حصر المؤثر في قسمين]
    (h_premise_5 : premise_5 M) -- [معلومية جواز التفاوت بالفعل]
    (h_premise_6 : premise_6 M) -- [ثبوت الفاعل المختار]
    (h_taqyid_premise_4 : taqyid_premise_4 M)
    : claim_0 M := by
  simp only [premise_1, premise_2, premise_3, premise_5, premise_6, taqyid_premise_4, claim_0, NecessaryAt, Necessary, PerpetualAt, Perpetual, GeneralPossibleAt, GeneralPossible, SpecialPossible, Actual, Impossible] at *
  classical
  have _w0 : F.World := F.w0
  obtain ⟨_e0⟩ := F.nonempty_entity
  have _hTempRefl := F.temp_refl
  have _hTempTrans := F.temp_trans
  have _hAccUniv := hFrame.acc_univ
  simp only [_hAccUniv, true_imp_iff, true_and] at *
  let _ent_0 : F.Entity := M.e_0
  first
  | { grind }
  | { apply Classical.byContradiction; intro _h_neg; simp only [Classical.not_forall, not_exists, Classical.not_imp, Classical.not_not] at *; first | { grind } | { aesop; done } }
  | { repeat intro; razi_saturate; first | { razi_close_exists } | { grind } | { aesop; done } | { tauto } }
  | { intro _w; try have _hb_0 := h_premise_1 _w; try have _hb_1 := h_premise_2 _w; try have _hb_2 := h_premise_3 _w M.e_0; try have _hb_3 := h_premise_3 _w _e0; try have _hb_4 := h_premise_5 _w; try have _hb_5 := h_premise_6 _w; try have _hb_6 := h_taqyid_premise_4 _w; try clear h_premise_1; try clear h_premise_2; try clear h_premise_3; try clear h_premise_5; try clear h_premise_6; try clear h_taqyid_premise_4; first | { aesop; done } | { grind } | { simp_all; first | { aesop; done } | { grind } } | { tauto } }
  | { aesop; done }
  | { tauto }

end Razi.Texts.RaziMatalib.CosmicDimensionMukhassis

-- Epistemic Axiom Audit (#print axioms)
#print axioms Razi.Texts.RaziMatalib.CosmicDimensionMukhassis.premises_consistent
#print axioms Razi.Texts.RaziMatalib.CosmicDimensionMukhassis.claim_0_valid
#print axioms Razi.Texts.RaziMatalib.CosmicDimensionMukhassis.man_sanad_3
#print axioms Razi.Texts.RaziMatalib.CosmicDimensionMukhassis.taqyid_consistent_4
#print axioms Razi.Texts.RaziMatalib.CosmicDimensionMukhassis.taqyid_valid_4

end
