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
# `Razi.Texts.KalamNonDeception.MusadaraTrap`

- **الكتاب:** آداب البحث والمناظرة — اختبار كشف المصادرة على المطلوب ( نموذج معياري )
- **المصنّف:** اختبار معرفي لنواة razi-lean مبني على إشكال صاحب المواقف في استحالة الكذب
- **المتن:** كشف المصادرة المقنّعة والمقدمات الحشوية غير المستعملة
- **الإطار الموجه:** `S5` (إطار S5 (الضرورة العقلية السينوية–الرازية))

**Epistemic Notice:** Formal validity verified relative to explicit premise hypotheses and modal frame assumptions below. Zero `sorry`, zero custom global `axiom`s.
-/

namespace Razi.Texts.KalamNonDeception.MusadaraTrap

structure Model (F : KripkeFrame) where
  /-- ذات: الواجب -/
  e_0 : F.Entity
  /-- ذات: الكلام الأزلي -/
  e_1 : F.Entity
  /-- مفهوم: واجب الوجود -/
  P_0 : Concept F
  /-- مفهوم: حي -/
  P_1 : Concept F
  /-- مفهوم: عالم -/
  P_2 : Concept F
  /-- مفهوم: قادر -/
  P_3 : Concept F
  /-- مفهوم: كاذب -/
  P_4 : Concept F
  /-- علاقة: يخبر بـ -/
  R_0 : Relation F

/-- مقدمة: [تصريح ذات: الواجب من واجب الوجود] (musadara_trap.mntq) -/
def premise_0 {F : KripkeFrame} (M : Model F) : Prop :=
  (NecessaryAt F F.w0 (fun (w_0 : F.World) => (M.P_0 w_0 M.e_0)))

/-- مقدمة: [الحياة] (musadara_trap.mntq) -/
def premise_1 {F : KripkeFrame} (M : Model F) : Prop :=
  (NecessaryAt F F.w0 (fun (w_0 : F.World) => (M.P_1 w_0 M.e_0)))

/-- مقدمة: [العلم] (musadara_trap.mntq) -/
def premise_2 {F : KripkeFrame} (M : Model F) : Prop :=
  (NecessaryAt F F.w0 (fun (w_0 : F.World) => (M.P_2 w_0 M.e_0)))

/-- مقدمة: [القدرة] (musadara_trap.mntq) -/
def premise_3 {F : KripkeFrame} (M : Model F) : Prop :=
  (NecessaryAt F F.w0 (fun (w_0 : F.World) => (M.P_3 w_0 M.e_0)))

/-- مقدمة: [امتناع الإخبار بالكذب مقنعا] (musadara_trap.mntq) -/
def premise_4 {F : KripkeFrame} (M : Model F) : Prop :=
  (NecessaryAt F F.w0 (fun (w_0 : F.World) => (¬ (∃ x_0 : F.Entity, ((M.P_4 w_0 x_0) ∧ (M.R_0 w_0 M.e_1 x_0))))))

/-- دعوى: [استحالة الكذب] (musadara_trap.mntq) -/
def claim_0 {F : KripkeFrame} (M : Model F) : Prop :=
  (NecessaryAt F F.w0 (fun (w_0 : F.World) => (¬ (∃ x_1 : F.Entity, ((M.P_4 w_0 x_1) ∧ (M.R_0 w_0 M.e_1 x_1))))))

def consistencyFrame : KripkeFrame :=
  finiteFrame 1 1 (by decide) (by decide)
    (fun w1 w2 => (w1.val == 0 && w2.val == 0))
    (fun w1 w2 => (w1.val == 0 && w2.val == 0))
    (by decide) (by decide)

def consistencyModel : Model consistencyFrame where
  e_0 := ⟨0, by decide⟩
  e_1 := ⟨0, by decide⟩
  P_0 := fun w x => ((w.val == 0 && x.val == 0)) = true
  P_1 := fun w x => ((w.val == 0 && x.val == 0)) = true
  P_2 := fun w x => ((w.val == 0 && x.val == 0)) = true
  P_3 := fun w x => ((w.val == 0 && x.val == 0)) = true
  P_4 := fun w x => (false) = true
  R_0 := fun w x y => (false) = true

/-- بوابة الاتساق الإلزامية (فحص الاتساق): المقدمات متسقة ولها نموذج كريبكي منتهٍ متحقق في الإطار المحدد. -/
theorem premises_consistent :
    ∃ (F : KripkeFrame) (_ : FrameS5 F) (M : Model F), premise_0 M ∧ premise_1 M ∧ premise_2 M ∧ premise_3 M ∧ premise_4 M := by
  refine ⟨consistencyFrame, ⟨by dsimp [consistencyFrame, finiteFrame]; decide⟩, consistencyModel, ?_⟩
  simp only [consistencyModel, consistencyFrame, finiteFrame, premise_0, premise_1, premise_2, premise_3, premise_4, NecessaryAt, Necessary, PerpetualAt, Perpetual, GeneralPossibleAt, GeneralPossible, SpecialPossible, Actual, Impossible]
  repeat' apply And.intro
  all_goals decide

/-- إثبات اللزوم الصوري للدعوى [استحالة الكذب] بناءً على الإطار `S5` والمقدمات الصريحة المستعملة فقط. -/
theorem claim_0_valid {F : KripkeFrame} (M : Model F)
    (hFrame : FrameS5 F)
    (h_premise_4 : premise_4 M) -- [امتناع الإخبار بالكذب مقنعا]
    : claim_0 M := by
  simp only [premise_4, claim_0, NecessaryAt, Necessary, PerpetualAt, Perpetual, GeneralPossibleAt, GeneralPossible, SpecialPossible, Actual, Impossible] at *
  classical
  have _w0 : F.World := F.w0
  obtain ⟨_e0⟩ := F.nonempty_entity
  have _hTempRefl := F.temp_refl
  have _hTempTrans := F.temp_trans
  have _hAccUniv := hFrame.acc_univ
  simp only [_hAccUniv, true_imp_iff, true_and] at *
  let _ent_0 : F.Entity := M.e_0
  let _ent_1 : F.Entity := M.e_1
  first
  | { grind }
  | { apply Classical.byContradiction; intro _h_neg; simp only [Classical.not_forall, not_exists, Classical.not_imp, Classical.not_not] at *; first | { grind } | { aesop; done } }
  | { repeat intro; razi_saturate; first | { razi_close_exists } | { grind } | { aesop; done } | { tauto } }
  | { intro _w; try have _hb_0 := h_premise_4 _w; try clear h_premise_4; first | { aesop; done } | { grind } | { simp_all; first | { aesop; done } | { grind } } | { tauto } }
  | { aesop; done }
  | { tauto }

end Razi.Texts.KalamNonDeception.MusadaraTrap

-- Epistemic Axiom Audit (#print axioms)
#print axioms Razi.Texts.KalamNonDeception.MusadaraTrap.premises_consistent
#print axioms Razi.Texts.KalamNonDeception.MusadaraTrap.claim_0_valid

end
