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
# `Razi.Texts.GhazaliIqtisad.RawGaps`

- **الكتاب:** الاقتصاد في الاعتقاد ( القطب الأول : الدعاوى ١ إلى ٤ ، كشف الفجوات دون مقدمات الشراح )
- **المصنّف:** الإمام أبو حامد محمد بن محمد الغزالي ( ت ٥٠٥ هـ )
- **المتن:** الترجمة الحرفية للدعاوى الأربع الأولى وكشف الفجوات آلياً بالنقض
- **الإطار الموجه:** `S4` (إطار S4 (انعكاسي متعدٍّ))

**Epistemic Notice:** Formal validity verified relative to explicit premise hypotheses and modal frame assumptions below. Zero `sorry`, zero custom global `axiom`s.
-/

namespace Razi.Texts.GhazaliIqtisad.RawGaps

structure Model (F : KripkeFrame) where
  /-- ذات: جسم العالم -/
  e_0 : F.Entity
  /-- ذات: سبب العالم -/
  e_1 : F.Entity
  /-- مفهوم: جسم -/
  P_0 : Concept F
  /-- مفهوم: موجود -/
  P_1 : Concept F
  /-- مفهوم: متحيز -/
  P_2 : Concept F
  /-- مفهوم: غير متحيز -/
  P_3 : Concept F
  /-- مفهوم: متحرك -/
  P_4 : Concept F
  /-- مفهوم: ساكن -/
  P_5 : Concept F
  /-- مفهوم: لا يخلو عن الحوادث -/
  P_6 : Concept F
  /-- مفهوم: حادث -/
  P_7 : Concept F
  /-- مفهوم: قديم -/
  P_8 : Concept F
  /-- مفهوم: مسبوق بعدم -/
  P_9 : Concept F
  /-- مفهوم: تسلسل لا نهاية له -/
  P_10 : Concept F
  /-- علاقة: له سبب -/
  R_0 : Relation F

/-- مقدمة: [تصريح ذات: جسم العالم من جسم] (raw_gaps.mntq) -/
def premise_0 {F : KripkeFrame} (M : Model F) : Prop :=
  (NecessaryAt F F.w0 (fun (w_0 : F.World) => (M.P_0 w_0 M.e_0)))

/-- مقدمة: [تصريح ذات: سبب العالم من موجود] (raw_gaps.mntq) -/
def premise_1 {F : KripkeFrame} (M : Model F) : Prop :=
  (NecessaryAt F F.w0 (fun (w_0 : F.World) => (M.P_1 w_0 M.e_1)))

/-- تقسيم: [قسمة الموجود] (raw_gaps.mntq) -/
def premise_2 {F : KripkeFrame} (M : Model F) : Prop :=
  (NecessaryAt F F.w0 (fun (w_0 : F.World) => (∀ x_0 : F.Entity, ((M.P_1 w_0 x_0) → (((M.P_2 w_0 x_0) ∨ (M.P_3 w_0 x_0)) ∧ (¬ ((M.P_2 w_0 x_0) ∧ (M.P_3 w_0 x_0))))))))

/-- مقدمة: [الجسم موجود] (raw_gaps.mntq) -/
def premise_3 {F : KripkeFrame} (M : Model F) : Prop :=
  (NecessaryAt F F.w0 (fun (w_0 : F.World) => (∀ x_1 : F.Entity, ((M.P_0 w_0 x_1) → (M.P_1 w_0 x_1)))))

/-- مقدمة: [الجسم متحيز] (raw_gaps.mntq) -/
def premise_4 {F : KripkeFrame} (M : Model F) : Prop :=
  (NecessaryAt F F.w0 (fun (w_0 : F.World) => (∀ x_2 : F.Entity, ((M.P_0 w_0 x_2) → (M.P_2 w_0 x_2)))))

/-- مقدمة: [المتحيز لا يخلو عن حركة أو سكون] (raw_gaps.mntq) -/
def premise_5 {F : KripkeFrame} (M : Model F) : Prop :=
  (NecessaryAt F F.w0 (fun (w_0 : F.World) => (∀ x_3 : F.Entity, ((M.P_2 w_0 x_3) → ((M.P_4 w_0 x_3) ∨ (M.P_5 w_0 x_3))))))

/-- مقدمة: [الحركة والسكون حوادث] (raw_gaps.mntq) -/
def premise_6 {F : KripkeFrame} (M : Model F) : Prop :=
  (NecessaryAt F F.w0 (fun (w_0 : F.World) => (∀ x_4 : F.Entity, (((M.P_4 w_0 x_4) ∨ (M.P_5 w_0 x_4)) → (M.P_6 w_0 x_4)))))

/-- مقدمة: [ما لا يخلو عن الحوادث حادث] (raw_gaps.mntq) -/
def premise_7 {F : KripkeFrame} (M : Model F) : Prop :=
  (NecessaryAt F F.w0 (fun (w_0 : F.World) => (∀ x_5 : F.Entity, ((M.P_6 w_0 x_5) → (M.P_7 w_0 x_5)))))

/-- مقدمة: [كل حادث له سبب] (raw_gaps.mntq) -/
def premise_8 {F : KripkeFrame} (M : Model F) : Prop :=
  (NecessaryAt F F.w0 (fun (w_0 : F.World) => (∀ x_6 : F.Entity, ((M.P_7 w_0 x_6) → (∃ x_7 : F.Entity, ((M.P_1 w_0 x_7) ∧ (M.R_0 w_0 x_6 x_7)))))))

/-- تقسيم: [حصر القديم والحادث في الموجود] (raw_gaps.mntq) -/
def premise_9 {F : KripkeFrame} (M : Model F) : Prop :=
  (NecessaryAt F F.w0 (fun (w_0 : F.World) => (∀ x_8 : F.Entity, ((M.P_1 w_0 x_8) → (((M.P_8 w_0 x_8) ∨ (M.P_7 w_0 x_8)) ∧ (¬ ((M.P_8 w_0 x_8) ∧ (M.P_7 w_0 x_8))))))))

/-- مقدمة: [القديم موجود غير مسبوق بعدم] (raw_gaps.mntq) -/
def premise_10 {F : KripkeFrame} (M : Model F) : Prop :=
  (Actual (F := F) (fun (w_0 : F.World) => (∀ x_9 : F.Entity, ((M.P_8 w_0 x_9) → ((M.P_1 w_0 x_9) ∧ (¬ (M.P_9 w_0 x_9)))))))

/-- مقدمة: [ارتباط العالم بسببه] (raw_gaps.mntq) -/
def premise_11 {F : KripkeFrame} (M : Model F) : Prop :=
  (NecessaryAt F F.w0 (fun (w_0 : F.World) => (M.R_0 w_0 M.e_0 M.e_1)))

/-- مقدمة: [لو تسلسلت الأسباب بلا نهاية لزم محال] (raw_gaps.mntq) -/
def premise_12 {F : KripkeFrame} (M : Model F) : Prop :=
  ((Actual (F := F) (fun (w_0 : F.World) => (∀ x_10 : F.Entity, ((M.P_1 w_0 x_10) → (M.P_7 w_0 x_10))))) → (Actual (F := F) (fun (w_1 : F.World) => (Actual (F := F) (fun (w_2 : F.World) => (∃ x_11 : F.Entity, (M.P_10 w_2 x_11)))))))

/-- مقدمة: [استحالة التسلسل] (raw_gaps.mntq) -/
def premise_13 {F : KripkeFrame} (M : Model F) : Prop :=
  (Actual (F := F) (fun (w_0 : F.World) => (¬ (∃ x_12 : F.Entity, (M.P_10 w_0 x_12)))))

/-- دعوى: [الدعوى ١أ: حدوث جسم العالم] (raw_gaps.mntq) -/
def claim_0 {F : KripkeFrame} (M : Model F) : Prop :=
  (NecessaryAt F F.w0 (fun (w_0 : F.World) => (M.P_7 w_0 M.e_0)))

/-- دعوى: [الدعوى ١ب: مغايرة السبب للعالم] (raw_gaps.mntq) -/
def claim_1 {F : KripkeFrame} (M : Model F) : Prop :=
  (NecessaryAt F F.w0 (fun (w_0 : F.World) => (¬ (M.e_1 = M.e_0))))

/-- دعوى: [الدعوى ٢أ: وجود قديم ما] (raw_gaps.mntq) -/
def claim_2 {F : KripkeFrame} (M : Model F) : Prop :=
  (Actual (F := F) (fun (w_0 : F.World) => (∃ x_13 : F.Entity, (M.P_8 w_0 x_13))))

/-- دعوى: [الدعوى ٢ب: قدم سبب العالم بعينه] (raw_gaps.mntq) -/
def claim_3 {F : KripkeFrame} (M : Model F) : Prop :=
  (NecessaryAt F F.w0 (fun (w_0 : F.World) => (M.P_8 w_0 M.e_1)))

/-- دعوى: [الدعوى ٣: استحالة عدم القديم] (raw_gaps.mntq) -/
def claim_4 {F : KripkeFrame} (M : Model F) : Prop :=
  (NecessaryAt F F.w0 (fun (w_0 : F.World) => (∀ x_14 : F.Entity, ((M.P_8 w_0 x_14) → (M.P_1 w_0 x_14)))))

/-- دعوى: [الدعوى ٤: تنزه القديم عن التحيز] (raw_gaps.mntq) -/
def claim_5 {F : KripkeFrame} (M : Model F) : Prop :=
  (NecessaryAt F F.w0 (fun (w_0 : F.World) => (∀ x_15 : F.Entity, ((M.P_8 w_0 x_15) → (¬ (M.P_2 w_0 x_15))))))

def consistencyFrame : KripkeFrame :=
  finiteFrame 1 2 (by decide) (by decide)
    (fun w1 w2 => (w1.val == 0 && w2.val == 0))
    (fun w1 w2 => (w1.val == 0 && w2.val == 0))
    (by decide) (by decide)

def consistencyModel : Model consistencyFrame where
  e_0 := ⟨0, by decide⟩
  e_1 := ⟨1, by decide⟩
  P_0 := fun w x => ((w.val == 0 && x.val == 0)) = true
  P_1 := fun w x => ((w.val == 0 && x.val == 0) || (w.val == 0 && x.val == 1)) = true
  P_2 := fun w x => ((w.val == 0 && x.val == 0)) = true
  P_3 := fun w x => ((w.val == 0 && x.val == 1)) = true
  P_4 := fun w x => ((w.val == 0 && x.val == 0)) = true
  P_5 := fun w x => (false) = true
  P_6 := fun w x => ((w.val == 0 && x.val == 0)) = true
  P_7 := fun w x => ((w.val == 0 && x.val == 0)) = true
  P_8 := fun w x => ((w.val == 0 && x.val == 1)) = true
  P_9 := fun w x => (false) = true
  P_10 := fun w x => (false) = true
  R_0 := fun w x y => ((w.val == 0 && x.val == 0 && y.val == 0) || (w.val == 0 && x.val == 0 && y.val == 1) || (w.val == 0 && x.val == 1 && y.val == 0) || (w.val == 0 && x.val == 1 && y.val == 1)) = true

/-- بوابة الاتساق الإلزامية (فحص الاتساق): المقدمات متسقة ولها نموذج كريبكي منتهٍ متحقق في الإطار المحدد. -/
theorem premises_consistent :
    ∃ (F : KripkeFrame) (_ : FrameS4 F) (M : Model F), premise_0 M ∧ premise_1 M ∧ premise_2 M ∧ premise_3 M ∧ premise_4 M ∧ premise_5 M ∧ premise_6 M ∧ premise_7 M ∧ premise_8 M ∧ premise_9 M ∧ premise_10 M ∧ premise_11 M ∧ premise_12 M ∧ premise_13 M := by
  refine ⟨consistencyFrame, ⟨by dsimp [consistencyFrame, finiteFrame]; decide, by dsimp [consistencyFrame, finiteFrame]; decide, by dsimp [consistencyFrame, finiteFrame]; decide⟩, consistencyModel, ?_⟩
  simp only [consistencyModel, consistencyFrame, finiteFrame, premise_0, premise_1, premise_2, premise_3, premise_4, premise_5, premise_6, premise_7, premise_8, premise_9, premise_10, premise_11, premise_12, premise_13, NecessaryAt, Necessary, PerpetualAt, Perpetual, GeneralPossibleAt, GeneralPossible, SpecialPossible, Actual, Impossible]
  repeat' apply And.intro
  all_goals decide

/-- إثبات اللزوم الصوري للدعوى [الدعوى ١أ: حدوث جسم العالم] بناءً على الإطار `S4` والمقدمات الصريحة المستعملة فقط. -/
theorem claim_0_valid {F : KripkeFrame} (M : Model F)
    (hFrame : FrameS4 F)
    (h_premise_0 : premise_0 M) -- [تصريح ذات: جسم العالم من جسم]
    (h_premise_4 : premise_4 M) -- [الجسم متحيز]
    (h_premise_5 : premise_5 M) -- [المتحيز لا يخلو عن حركة أو سكون]
    (h_premise_6 : premise_6 M) -- [الحركة والسكون حوادث]
    (h_premise_7 : premise_7 M) -- [ما لا يخلو عن الحوادث حادث]
    : claim_0 M := by
  simp only [premise_0, premise_4, premise_5, premise_6, premise_7, claim_0, NecessaryAt, Necessary, PerpetualAt, Perpetual, GeneralPossibleAt, GeneralPossible, SpecialPossible, Actual, Impossible] at *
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
  | { intro _w; try intro _hacc; try have _hb_0 := h_premise_0 _w _hacc; try have _hb_1 := h_premise_4 _w _hacc M.e_0; try have _hb_2 := h_premise_4 _w _hacc M.e_1; try have _hb_3 := h_premise_4 _w _hacc _e0; try have _hb_4 := h_premise_5 _w _hacc M.e_0; try have _hb_5 := h_premise_5 _w _hacc M.e_1; try have _hb_6 := h_premise_5 _w _hacc _e0; try have _hb_7 := h_premise_6 _w _hacc M.e_0; try have _hb_8 := h_premise_6 _w _hacc M.e_1; try have _hb_9 := h_premise_6 _w _hacc _e0; try have _hb_10 := h_premise_7 _w _hacc M.e_0; try have _hb_11 := h_premise_7 _w _hacc M.e_1; try have _hb_12 := h_premise_7 _w _hacc _e0; try clear h_premise_0; try clear h_premise_4; try clear h_premise_5; try clear h_premise_6; try clear h_premise_7; first | { aesop; done } | { grind } | { simp_all; first | { aesop; done } | { grind } } | { tauto } }
  | { aesop; done }
  | { tauto }

def naqd_frame_1 : KripkeFrame :=
  finiteFrame 1 2 (by decide) (by decide)
    (fun w1 w2 => (w1.val == 0 && w2.val == 0))
    (fun w1 w2 => (w1.val == 0 && w2.val == 0))
    (by decide) (by decide)

def naqd_countermodel_1 : Model naqd_frame_1 where
  e_0 := ⟨1, by decide⟩
  e_1 := ⟨1, by decide⟩
  P_0 := fun w x => ((w.val == 0 && x.val == 1)) = true
  P_1 := fun w x => ((w.val == 0 && x.val == 0) || (w.val == 0 && x.val == 1)) = true
  P_2 := fun w x => ((w.val == 0 && x.val == 1)) = true
  P_3 := fun w x => ((w.val == 0 && x.val == 0)) = true
  P_4 := fun w x => (false) = true
  P_5 := fun w x => ((w.val == 0 && x.val == 1)) = true
  P_6 := fun w x => ((w.val == 0 && x.val == 1)) = true
  P_7 := fun w x => ((w.val == 0 && x.val == 1)) = true
  P_8 := fun w x => ((w.val == 0 && x.val == 0)) = true
  P_9 := fun w x => (false) = true
  P_10 := fun w x => (false) = true
  R_0 := fun w x y => ((w.val == 0 && x.val == 0 && y.val == 0) || (w.val == 0 && x.val == 0 && y.val == 1) || (w.val == 0 && x.val == 1 && y.val == 0) || (w.val == 0 && x.val == 1 && y.val == 1)) = true

/-- نقض آلي (نموذج كريبكي مضاد في الإطار `S4`): تحقق جميع المقدمات مع بطلان الدعوى [الدعوى ١ب: مغايرة السبب للعالم]. -/
theorem naqd_claim_1_refuted :
    ∃ (F : KripkeFrame) (_ : FrameS4 F) (M : Model F), (premise_0 M ∧ premise_1 M ∧ premise_2 M ∧ premise_3 M ∧ premise_4 M ∧ premise_5 M ∧ premise_6 M ∧ premise_7 M ∧ premise_8 M ∧ premise_9 M ∧ premise_10 M ∧ premise_11 M ∧ premise_12 M ∧ premise_13 M) ∧ ¬ claim_1 M := by
  refine ⟨naqd_frame_1, ⟨by dsimp [naqd_frame_1, finiteFrame]; decide, by dsimp [naqd_frame_1, finiteFrame]; decide, by dsimp [naqd_frame_1, finiteFrame]; decide⟩, naqd_countermodel_1, ?_⟩
  simp only [naqd_countermodel_1, naqd_frame_1, finiteFrame, premise_0, premise_1, premise_2, premise_3, premise_4, premise_5, premise_6, premise_7, premise_8, premise_9, premise_10, premise_11, premise_12, premise_13, claim_1, NecessaryAt, Necessary, PerpetualAt, Perpetual, GeneralPossibleAt, GeneralPossible, SpecialPossible, Actual, Impossible]
  repeat' apply And.intro
  all_goals decide

/-- إثبات اللزوم الصوري للدعوى [الدعوى ٢أ: وجود قديم ما] بناءً على الإطار `S4` والمقدمات الصريحة المستعملة فقط. -/
theorem claim_2_valid {F : KripkeFrame} (M : Model F)
    (hFrame : FrameS4 F)
    (h_premise_9 : premise_9 M) -- [حصر القديم والحادث في الموجود]
    (h_premise_12 : premise_12 M) -- [لو تسلسلت الأسباب بلا نهاية لزم محال]
    (h_premise_13 : premise_13 M) -- [استحالة التسلسل]
    : claim_2 M := by
  simp only [premise_9, premise_12, premise_13, claim_2, NecessaryAt, Necessary, PerpetualAt, Perpetual, GeneralPossibleAt, GeneralPossible, SpecialPossible, Actual, Impossible] at *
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
  | { intro _w; try intro _hacc; try have _hb_0 := h_premise_9 _w _hacc M.e_0; try have _hb_1 := h_premise_9 _w _hacc M.e_1; try have _hb_2 := h_premise_9 _w _hacc _e0; try have _hb_3 := h_premise_12 _w _hacc; try have _hb_4 := h_premise_13 _w _hacc; try clear h_premise_9; try clear h_premise_12; try clear h_premise_13; first | { aesop; done } | { grind } | { simp_all; first | { aesop; done } | { grind } } | { tauto } }
  | { aesop; done }
  | { tauto }

def naqd_frame_3 : KripkeFrame :=
  finiteFrame 1 2 (by decide) (by decide)
    (fun w1 w2 => (w1.val == 0 && w2.val == 0))
    (fun w1 w2 => (w1.val == 0 && w2.val == 0))
    (by decide) (by decide)

def naqd_countermodel_3 : Model naqd_frame_3 where
  e_0 := ⟨1, by decide⟩
  e_1 := ⟨1, by decide⟩
  P_0 := fun w x => ((w.val == 0 && x.val == 1)) = true
  P_1 := fun w x => ((w.val == 0 && x.val == 0) || (w.val == 0 && x.val == 1)) = true
  P_2 := fun w x => ((w.val == 0 && x.val == 1)) = true
  P_3 := fun w x => ((w.val == 0 && x.val == 0)) = true
  P_4 := fun w x => (false) = true
  P_5 := fun w x => ((w.val == 0 && x.val == 1)) = true
  P_6 := fun w x => ((w.val == 0 && x.val == 1)) = true
  P_7 := fun w x => ((w.val == 0 && x.val == 1)) = true
  P_8 := fun w x => ((w.val == 0 && x.val == 0)) = true
  P_9 := fun w x => (false) = true
  P_10 := fun w x => (false) = true
  R_0 := fun w x y => ((w.val == 0 && x.val == 0 && y.val == 0) || (w.val == 0 && x.val == 0 && y.val == 1) || (w.val == 0 && x.val == 1 && y.val == 0) || (w.val == 0 && x.val == 1 && y.val == 1)) = true

/-- نقض آلي (نموذج كريبكي مضاد في الإطار `S4`): تحقق جميع المقدمات مع بطلان الدعوى [الدعوى ٢ب: قدم سبب العالم بعينه]. -/
theorem naqd_claim_3_refuted :
    ∃ (F : KripkeFrame) (_ : FrameS4 F) (M : Model F), (premise_0 M ∧ premise_1 M ∧ premise_2 M ∧ premise_3 M ∧ premise_4 M ∧ premise_5 M ∧ premise_6 M ∧ premise_7 M ∧ premise_8 M ∧ premise_9 M ∧ premise_10 M ∧ premise_11 M ∧ premise_12 M ∧ premise_13 M) ∧ ¬ claim_3 M := by
  refine ⟨naqd_frame_3, ⟨by dsimp [naqd_frame_3, finiteFrame]; decide, by dsimp [naqd_frame_3, finiteFrame]; decide, by dsimp [naqd_frame_3, finiteFrame]; decide⟩, naqd_countermodel_3, ?_⟩
  simp only [naqd_countermodel_3, naqd_frame_3, finiteFrame, premise_0, premise_1, premise_2, premise_3, premise_4, premise_5, premise_6, premise_7, premise_8, premise_9, premise_10, premise_11, premise_12, premise_13, claim_3, NecessaryAt, Necessary, PerpetualAt, Perpetual, GeneralPossibleAt, GeneralPossible, SpecialPossible, Actual, Impossible]
  repeat' apply And.intro
  all_goals decide

def naqd_frame_4 : KripkeFrame :=
  finiteFrame 2 2 (by decide) (by decide)
    (fun w1 w2 => (w1.val == 0 && w2.val == 0) || (w1.val == 0 && w2.val == 1) || (w1.val == 1 && w2.val == 0) || (w1.val == 1 && w2.val == 1))
    (fun w1 w2 => (w1.val == 0 && w2.val == 0) || (w1.val == 0 && w2.val == 1) || (w1.val == 1 && w2.val == 0) || (w1.val == 1 && w2.val == 1))
    (by decide) (by decide)

def naqd_countermodel_4 : Model naqd_frame_4 where
  e_0 := ⟨1, by decide⟩
  e_1 := ⟨1, by decide⟩
  P_0 := fun w x => ((w.val == 0 && x.val == 1) || (w.val == 1 && x.val == 1)) = true
  P_1 := fun w x => ((w.val == 0 && x.val == 0) || (w.val == 0 && x.val == 1) || (w.val == 1 && x.val == 1)) = true
  P_2 := fun w x => ((w.val == 0 && x.val == 1) || (w.val == 1 && x.val == 1)) = true
  P_3 := fun w x => ((w.val == 0 && x.val == 0)) = true
  P_4 := fun w x => (false) = true
  P_5 := fun w x => ((w.val == 0 && x.val == 1) || (w.val == 1 && x.val == 1)) = true
  P_6 := fun w x => ((w.val == 0 && x.val == 1) || (w.val == 1 && x.val == 1)) = true
  P_7 := fun w x => ((w.val == 0 && x.val == 1) || (w.val == 1 && x.val == 0) || (w.val == 1 && x.val == 1)) = true
  P_8 := fun w x => ((w.val == 0 && x.val == 0) || (w.val == 1 && x.val == 0)) = true
  P_9 := fun w x => (false) = true
  P_10 := fun w x => (false) = true
  R_0 := fun w x y => ((w.val == 0 && x.val == 0 && y.val == 0) || (w.val == 0 && x.val == 0 && y.val == 1) || (w.val == 0 && x.val == 1 && y.val == 0) || (w.val == 0 && x.val == 1 && y.val == 1) || (w.val == 1 && x.val == 0 && y.val == 0) || (w.val == 1 && x.val == 0 && y.val == 1) || (w.val == 1 && x.val == 1 && y.val == 0) || (w.val == 1 && x.val == 1 && y.val == 1)) = true

/-- نقض آلي (نموذج كريبكي مضاد في الإطار `S4`): تحقق جميع المقدمات مع بطلان الدعوى [الدعوى ٣: استحالة عدم القديم]. -/
theorem naqd_claim_4_refuted :
    ∃ (F : KripkeFrame) (_ : FrameS4 F) (M : Model F), (premise_0 M ∧ premise_1 M ∧ premise_2 M ∧ premise_3 M ∧ premise_4 M ∧ premise_5 M ∧ premise_6 M ∧ premise_7 M ∧ premise_8 M ∧ premise_9 M ∧ premise_10 M ∧ premise_11 M ∧ premise_12 M ∧ premise_13 M) ∧ ¬ claim_4 M := by
  refine ⟨naqd_frame_4, ⟨by dsimp [naqd_frame_4, finiteFrame]; decide, by dsimp [naqd_frame_4, finiteFrame]; decide, by dsimp [naqd_frame_4, finiteFrame]; decide⟩, naqd_countermodel_4, ?_⟩
  simp only [naqd_countermodel_4, naqd_frame_4, finiteFrame, premise_0, premise_1, premise_2, premise_3, premise_4, premise_5, premise_6, premise_7, premise_8, premise_9, premise_10, premise_11, premise_12, premise_13, claim_4, NecessaryAt, Necessary, PerpetualAt, Perpetual, GeneralPossibleAt, GeneralPossible, SpecialPossible, Actual, Impossible]
  repeat' apply And.intro
  all_goals decide

def naqd_frame_5 : KripkeFrame :=
  finiteFrame 2 2 (by decide) (by decide)
    (fun w1 w2 => (w1.val == 0 && w2.val == 0) || (w1.val == 0 && w2.val == 1) || (w1.val == 1 && w2.val == 0) || (w1.val == 1 && w2.val == 1))
    (fun w1 w2 => (w1.val == 0 && w2.val == 0) || (w1.val == 0 && w2.val == 1) || (w1.val == 1 && w2.val == 0) || (w1.val == 1 && w2.val == 1))
    (by decide) (by decide)

def naqd_countermodel_5 : Model naqd_frame_5 where
  e_0 := ⟨1, by decide⟩
  e_1 := ⟨1, by decide⟩
  P_0 := fun w x => ((w.val == 0 && x.val == 1) || (w.val == 1 && x.val == 1)) = true
  P_1 := fun w x => ((w.val == 0 && x.val == 0) || (w.val == 0 && x.val == 1) || (w.val == 1 && x.val == 1)) = true
  P_2 := fun w x => ((w.val == 0 && x.val == 1) || (w.val == 1 && x.val == 0) || (w.val == 1 && x.val == 1)) = true
  P_3 := fun w x => ((w.val == 0 && x.val == 0)) = true
  P_4 := fun w x => ((w.val == 0 && x.val == 1) || (w.val == 1 && x.val == 0) || (w.val == 1 && x.val == 1)) = true
  P_5 := fun w x => ((w.val == 0 && x.val == 1) || (w.val == 1 && x.val == 0) || (w.val == 1 && x.val == 1)) = true
  P_6 := fun w x => ((w.val == 0 && x.val == 1) || (w.val == 1 && x.val == 0) || (w.val == 1 && x.val == 1)) = true
  P_7 := fun w x => ((w.val == 0 && x.val == 1) || (w.val == 1 && x.val == 0) || (w.val == 1 && x.val == 1)) = true
  P_8 := fun w x => ((w.val == 0 && x.val == 0) || (w.val == 1 && x.val == 0)) = true
  P_9 := fun w x => (false) = true
  P_10 := fun w x => (false) = true
  R_0 := fun w x y => ((w.val == 0 && x.val == 0 && y.val == 0) || (w.val == 0 && x.val == 0 && y.val == 1) || (w.val == 0 && x.val == 1 && y.val == 0) || (w.val == 0 && x.val == 1 && y.val == 1) || (w.val == 1 && x.val == 0 && y.val == 0) || (w.val == 1 && x.val == 0 && y.val == 1) || (w.val == 1 && x.val == 1 && y.val == 0) || (w.val == 1 && x.val == 1 && y.val == 1)) = true

/-- نقض آلي (نموذج كريبكي مضاد في الإطار `S4`): تحقق جميع المقدمات مع بطلان الدعوى [الدعوى ٤: تنزه القديم عن التحيز]. -/
theorem naqd_claim_5_refuted :
    ∃ (F : KripkeFrame) (_ : FrameS4 F) (M : Model F), (premise_0 M ∧ premise_1 M ∧ premise_2 M ∧ premise_3 M ∧ premise_4 M ∧ premise_5 M ∧ premise_6 M ∧ premise_7 M ∧ premise_8 M ∧ premise_9 M ∧ premise_10 M ∧ premise_11 M ∧ premise_12 M ∧ premise_13 M) ∧ ¬ claim_5 M := by
  refine ⟨naqd_frame_5, ⟨by dsimp [naqd_frame_5, finiteFrame]; decide, by dsimp [naqd_frame_5, finiteFrame]; decide, by dsimp [naqd_frame_5, finiteFrame]; decide⟩, naqd_countermodel_5, ?_⟩
  simp only [naqd_countermodel_5, naqd_frame_5, finiteFrame, premise_0, premise_1, premise_2, premise_3, premise_4, premise_5, premise_6, premise_7, premise_8, premise_9, premise_10, premise_11, premise_12, premise_13, claim_5, NecessaryAt, Necessary, PerpetualAt, Perpetual, GeneralPossibleAt, GeneralPossible, SpecialPossible, Actual, Impossible]
  repeat' apply And.intro
  all_goals decide

end Razi.Texts.GhazaliIqtisad.RawGaps

-- Epistemic Axiom Audit (#print axioms)
#print axioms Razi.Texts.GhazaliIqtisad.RawGaps.premises_consistent
#print axioms Razi.Texts.GhazaliIqtisad.RawGaps.claim_0_valid
#print axioms Razi.Texts.GhazaliIqtisad.RawGaps.naqd_claim_1_refuted
#print axioms Razi.Texts.GhazaliIqtisad.RawGaps.claim_2_valid
#print axioms Razi.Texts.GhazaliIqtisad.RawGaps.naqd_claim_3_refuted
#print axioms Razi.Texts.GhazaliIqtisad.RawGaps.naqd_claim_4_refuted
#print axioms Razi.Texts.GhazaliIqtisad.RawGaps.naqd_claim_5_refuted

end
