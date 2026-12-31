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
# `Razi.Texts.RaziMatalib.ShamsiyyaDaimaVsDaruriyya`

- **الكتاب:** الرسالة الشمسية في القواعد المنطقية ( المقالة الثانية — القضايا الموجهة البسائط )
- **المصنّف:** نجم الدين علي بن عمر الكاتبي القزويني ( ت ٦٧٥ هـ ) وشرح قطب الدين الرازي ( ت ٧٦٦ هـ )
- **المتن:** الضرورية المطلقة والدائمة المطلقة
- **الإطار الموجه:** `S4` (إطار S4 (انعكاسي متعدٍّ))

**Epistemic Notice:** Formal validity verified relative to explicit premise hypotheses and modal frame assumptions below. Zero `sorry`, zero custom global `axiom`s.
-/

namespace Razi.Texts.RaziMatalib.ShamsiyyaDaimaVsDaruriyya

structure Model (F : KripkeFrame) where
  /-- ذات: الإنسان -/
  e_0 : F.Entity
  /-- ذات: الفلك -/
  e_1 : F.Entity
  /-- مفهوم: موجود -/
  P_0 : Concept F
  /-- مفهوم: حيوان -/
  P_1 : Concept F
  /-- مفهوم: حجر -/
  P_2 : Concept F
  /-- مفهوم: متحرك -/
  P_3 : Concept F

/-- مقدمة: [تصريح ذات: الإنسان من موجود] (shamsiyya_daima_vs_daruriyya.mntq) -/
def premise_0 {F : KripkeFrame} (M : Model F) : Prop :=
  (NecessaryAt F F.w0 (fun (w_0 : F.World) => (M.P_0 w_0 M.e_0)))

/-- مقدمة: [تصريح ذات: الفلك من موجود] (shamsiyya_daima_vs_daruriyya.mntq) -/
def premise_1 {F : KripkeFrame} (M : Model F) : Prop :=
  (NecessaryAt F F.w0 (fun (w_0 : F.World) => (M.P_0 w_0 M.e_1)))

/-- مقدمة: [ضرورية إيجابية من المتن] (shamsiyya_daima_vs_daruriyya.mntq) -/
def premise_2 {F : KripkeFrame} (M : Model F) : Prop :=
  (NecessaryAt F F.w0 (fun (w_0 : F.World) => (M.P_1 w_0 M.e_0)))

/-- مقدمة: [ضرورية سلبية من المتن] (shamsiyya_daima_vs_daruriyya.mntq) -/
def premise_3 {F : KripkeFrame} (M : Model F) : Prop :=
  (NecessaryAt F F.w0 (fun (w_0 : F.World) => (¬ (M.P_2 w_0 M.e_0))))

/-- مقدمة: [دائمة مطلقة] (shamsiyya_daima_vs_daruriyya.mntq) -/
def premise_4 {F : KripkeFrame} (M : Model F) : Prop :=
  (PerpetualAt F F.w0 (fun (w_0 : F.World) => (M.P_3 w_0 M.e_1)))

/-- دعوى: [الضرورة تستلزم الدوام] (shamsiyya_daima_vs_daruriyya.mntq) -/
def claim_0 {F : KripkeFrame} (M : Model F) : Prop :=
  (PerpetualAt F F.w0 (fun (w_0 : F.World) => (M.P_1 w_0 M.e_0)))

/-- دعوى: [الدوام يستلزم الضرورة] (shamsiyya_daima_vs_daruriyya.mntq) -/
def claim_1 {F : KripkeFrame} (M : Model F) : Prop :=
  (NecessaryAt F F.w0 (fun (w_0 : F.World) => (M.P_3 w_0 M.e_1)))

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
  P_2 := fun w x => (false) = true
  P_3 := fun w x => ((w.val == 0 && x.val == 0)) = true

/-- بوابة الاتساق الإلزامية (فحص الاتساق): المقدمات متسقة ولها نموذج كريبكي منتهٍ متحقق في الإطار المحدد. -/
theorem premises_consistent :
    ∃ (F : KripkeFrame) (_ : FrameS4 F) (M : Model F), premise_0 M ∧ premise_1 M ∧ premise_2 M ∧ premise_3 M ∧ premise_4 M := by
  refine ⟨consistencyFrame, ⟨by dsimp [consistencyFrame, finiteFrame]; decide, by dsimp [consistencyFrame, finiteFrame]; decide, by dsimp [consistencyFrame, finiteFrame]; decide⟩, consistencyModel, ?_⟩
  simp only [consistencyModel, consistencyFrame, finiteFrame, premise_0, premise_1, premise_2, premise_3, premise_4, NecessaryAt, Necessary, PerpetualAt, Perpetual, GeneralPossibleAt, GeneralPossible, SpecialPossible, Actual, Impossible]
  repeat' apply And.intro
  all_goals decide

/-- إثبات اللزوم الصوري للدعوى [الضرورة تستلزم الدوام] بناءً على الإطار `S4` والمقدمات الصريحة المستعملة فقط. -/
theorem claim_0_valid {F : KripkeFrame} (M : Model F)
    (hFrame : FrameS4 F)
    (h_premise_2 : premise_2 M) -- [ضرورية إيجابية من المتن]
    : claim_0 M := by
  simp only [premise_2, claim_0, NecessaryAt, Necessary, PerpetualAt, Perpetual, GeneralPossibleAt, GeneralPossible, SpecialPossible, Actual, Impossible] at *
  classical
  have _w0 : F.World := F.w0
  obtain ⟨_e0⟩ := F.nonempty_entity
  have _hTempRefl := F.temp_refl
  have _hTempTrans := F.temp_trans
  have _hAccRefl := hFrame.acc_refl
  have _hAccTrans := hFrame.acc_trans
  have _hTempSubAcc := hFrame.temp_sub_acc
  let _ent_0 : F.Entity := M.e_0
  let _ent_1 : F.Entity := M.e_1
  first
  | { grind }
  | { apply Classical.byContradiction; intro _h_neg; simp only [Classical.not_forall, not_exists, Classical.not_imp, Classical.not_not] at *; first | { grind } | { aesop; done } }
  | { repeat intro; razi_saturate; first | { razi_close_exists } | { grind } | { aesop; done } | { tauto } }
  | { intro _w; try intro _hacc; try have _hb_0 := h_premise_2 _w _hacc; try clear h_premise_2; first | { aesop; done } | { grind } | { simp_all; first | { aesop; done } | { grind } } | { tauto } }
  | { aesop; done }
  | { tauto }

def naqd_frame_1 : KripkeFrame :=
  finiteFrame 2 1 (by decide) (by decide)
    (fun w1 w2 => (w1.val == 0 && w2.val == 0) || (w1.val == 0 && w2.val == 1) || (w1.val == 1 && w2.val == 0) || (w1.val == 1 && w2.val == 1))
    (fun w1 w2 => (w1.val == 0 && w2.val == 0) || (w1.val == 1 && w2.val == 0) || (w1.val == 1 && w2.val == 1))
    (by decide) (by decide)

def naqd_countermodel_1 : Model naqd_frame_1 where
  e_0 := ⟨0, by decide⟩
  e_1 := ⟨0, by decide⟩
  P_0 := fun w x => ((w.val == 0 && x.val == 0) || (w.val == 1 && x.val == 0)) = true
  P_1 := fun w x => ((w.val == 0 && x.val == 0) || (w.val == 1 && x.val == 0)) = true
  P_2 := fun w x => (false) = true
  P_3 := fun w x => ((w.val == 0 && x.val == 0)) = true

/-- نقض آلي (نموذج كريبكي مضاد في الإطار `S4`): تحقق جميع المقدمات مع بطلان الدعوى [الدوام يستلزم الضرورة]. -/
theorem naqd_claim_1_refuted :
    ∃ (F : KripkeFrame) (_ : FrameS4 F) (M : Model F), (premise_0 M ∧ premise_1 M ∧ premise_2 M ∧ premise_3 M ∧ premise_4 M) ∧ ¬ claim_1 M := by
  refine ⟨naqd_frame_1, ⟨by dsimp [naqd_frame_1, finiteFrame]; decide, by dsimp [naqd_frame_1, finiteFrame]; decide, by dsimp [naqd_frame_1, finiteFrame]; decide⟩, naqd_countermodel_1, ?_⟩
  simp only [naqd_countermodel_1, naqd_frame_1, finiteFrame, premise_0, premise_1, premise_2, premise_3, premise_4, claim_1, NecessaryAt, Necessary, PerpetualAt, Perpetual, GeneralPossibleAt, GeneralPossible, SpecialPossible, Actual, Impossible]
  repeat' apply And.intro
  all_goals decide

end Razi.Texts.RaziMatalib.ShamsiyyaDaimaVsDaruriyya

-- Epistemic Axiom Audit (#print axioms)
#print axioms Razi.Texts.RaziMatalib.ShamsiyyaDaimaVsDaruriyya.premises_consistent
#print axioms Razi.Texts.RaziMatalib.ShamsiyyaDaimaVsDaruriyya.claim_0_valid
#print axioms Razi.Texts.RaziMatalib.ShamsiyyaDaimaVsDaruriyya.naqd_claim_1_refuted

end
