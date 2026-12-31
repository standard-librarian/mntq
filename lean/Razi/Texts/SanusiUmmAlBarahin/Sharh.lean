import Razi.Core
import Mathlib.Tactic.Tauto
import Aesop

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false

open Razi.Core

/-!
# `Razi.Texts.SanusiUmmAlBarahin.Sharh`

- **الكتاب:** شرح أم البراهين
- **المصنّف:** الإمام محمد بن يوسف السنوسي
- **المتن:** أم البراهين
- **الشرح:** شرح العقيدة الصغرى ( أم البراهين )

**Epistemic Notice:** Formal validity verified relative to explicit premise hypotheses below. Zero `sorry`, zero custom global `axiom`s.
-/

namespace Razi.Texts.SanusiUmmAlBarahin.Sharh

structure Model (F : KripkeFrame) where
  /-- ذات: العالم -/
  e_0 : F.Entity
  /-- ذات: الرسول -/
  e_1 : F.Entity
  /-- مفهوم: موجود -/
  P_0 : Concept F
  /-- مفهوم: واجب الوجود -/
  P_1 : Concept F
  /-- مفهوم: ممكن الوجود -/
  P_2 : Concept F
  /-- مفهوم: مستحيل الوجود -/
  P_3 : Concept F
  /-- مفهوم: مرجّح -/
  P_4 : Concept F
  /-- مفهوم: مركب -/
  P_5 : Concept F
  /-- مفهوم: محتاج إلى أجزائه -/
  P_6 : Concept F
  /-- مفهوم: قادر على كل ممكن -/
  P_7 : Concept F
  /-- مفهوم: إرادة مغايرة -/
  P_8 : Concept F
  /-- مفهوم: تمانع الإرادتين -/
  P_9 : Concept F
  /-- مفهوم: مؤيد بالمعجزة -/
  P_10 : Concept F
  /-- مفهوم: صادق في التبليغ -/
  P_11 : Concept F
  /-- مفهوم: عالم بالمقدورات -/
  P_12 : Concept F
  /-- علاقة: محتاج إلى -/
  R_0 : Relation F
  /-- علاقة: ينتهي إلى -/
  R_1 : Relation F

/-- مقدمة: [تصريح ذات: العالم من موجود] (matn.mntq) -/
def premise_0 {F : KripkeFrame} (M : Model F) : Prop :=
  (Necessary (F := F) (fun (w_0 : F.World) => (M.P_0 w_0 M.e_0)))

/-- مقدمة: [تصريح ذات: الرسول من موجود] (matn.mntq) -/
def premise_1 {F : KripkeFrame} (M : Model F) : Prop :=
  (Necessary (F := F) (fun (w_0 : F.World) => (M.P_0 w_0 M.e_1)))

/-- تقسيم: [حصر القسمة العقلية] (matn.mntq) -/
def premise_2 {F : KripkeFrame} (M : Model F) : Prop :=
  (Necessary (F := F) (fun (w_0 : F.World) => (∀ x_0 : F.Entity, ((M.P_0 w_0 x_0) → (((M.P_1 w_0 x_0) ∨ (M.P_2 w_0 x_0)) ∧ (¬ ((M.P_1 w_0 x_0) ∧ (M.P_2 w_0 x_0))))))))

/-- مقدمة: [انتفاء المستحيل] (matn.mntq) -/
def premise_3 {F : KripkeFrame} (M : Model F) : Prop :=
  (Necessary (F := F) (fun (w_0 : F.World) => (¬ (∃ x_1 : F.Entity, (M.P_3 w_0 x_1)))))

/-- مقدمة: [إمكان العالم] (matn.mntq) -/
def premise_4 {F : KripkeFrame} (M : Model F) : Prop :=
  (Necessary (F := F) (fun (w_0 : F.World) => (M.P_2 w_0 M.e_0)))

/-- مقدمة: [افتقار الممكن] (matn.mntq) -/
def premise_5 {F : KripkeFrame} (M : Model F) : Prop :=
  (Necessary (F := F) (fun (w_0 : F.World) => (∀ x_2 : F.Entity, ((M.P_2 w_0 x_2) → (∃ x_3 : F.Entity, ((M.P_4 w_0 x_3) ∧ ((M.R_0 w_0 x_2 x_3) ∧ (¬ (x_3 = x_2)))))))))

/-- قاعدة علاقة: [لا انعكاس الاحتياج] (matn.mntq) -/
def premise_6 {F : KripkeFrame} (M : Model F) : Prop :=
  (Necessary (F := F) (fun (w_0 : F.World) => (∀ x_4 : F.Entity, (¬ (M.R_0 w_0 x_4 x_4)))))

/-- مقدمة: [انتهاء الممكن للواجب] (matn.mntq) -/
def premise_7 {F : KripkeFrame} (M : Model F) : Prop :=
  (Necessary (F := F) (fun (w_0 : F.World) => (∀ x_7 : F.Entity, ((M.P_2 w_0 x_7) → (∃ x_8 : F.Entity, ((M.P_1 w_0 x_8) ∧ (M.R_1 w_0 x_7 x_8)))))))

/-- مقدمة: [افتقار المركب] (matn.mntq) -/
def premise_8 {F : KripkeFrame} (M : Model F) : Prop :=
  (Necessary (F := F) (fun (w_0 : F.World) => (∀ x_10 : F.Entity, ((M.P_5 w_0 x_10) → (M.P_6 w_0 x_10)))))

/-- مقدمة: [إمكان المفتقر] (matn.mntq) -/
def premise_9 {F : KripkeFrame} (M : Model F) : Prop :=
  (Necessary (F := F) (fun (w_0 : F.World) => (∀ x_11 : F.Entity, ((M.P_6 w_0 x_11) → (M.P_2 w_0 x_11)))))

/-- مقدمة: [تباين الواجب والممكن] (matn.mntq) -/
def premise_10 {F : KripkeFrame} (M : Model F) : Prop :=
  (Necessary (F := F) (fun (w_0 : F.World) => (∀ x_12 : F.Entity, ((M.P_1 w_0 x_12) → (¬ (M.P_2 w_0 x_12))))))

/-- مقدمة: [شمول القدرة] (matn.mntq) -/
def premise_11 {F : KripkeFrame} (M : Model F) : Prop :=
  (Necessary (F := F) (fun (w_0 : F.World) => (∀ x_14 : F.Entity, ((M.P_1 w_0 x_14) → (M.P_7 w_0 x_14)))))

/-- مقدمة: [تعدد الواجب وتعدد الإرادة] (matn.mntq) -/
def premise_12 {F : KripkeFrame} (M : Model F) : Prop :=
  ((¬ (Necessary (F := F) (fun (w_0 : F.World) => (∀ x_15 : F.Entity, (∀ x_16 : F.Entity, (((M.P_1 w_0 x_15) ∧ (M.P_1 w_0 x_16)) → (x_15 = x_16))))))) → (Necessary (F := F) (fun (w_1 : F.World) => (Necessary (F := F) (fun (w_2 : F.World) => (∃ x_17 : F.Entity, (M.P_8 w_2 x_17)))))))

/-- مقدمة: [مخالفة الإرادتين بالإمكان] (matn.mntq) -/
def premise_13 {F : KripkeFrame} (M : Model F) : Prop :=
  ((Necessary (F := F) (fun (w_0 : F.World) => (∃ x_18 : F.Entity, (M.P_8 w_0 x_18)))) → (Necessary (F := F) (fun (w_1 : F.World) => (GeneralPossible (F := F) (fun (w_2 : F.World) => (∃ x_19 : F.Entity, (M.P_9 w_2 x_19)))))))

/-- مقدمة: [استحالة التمانع] (matn.mntq) -/
def premise_14 {F : KripkeFrame} (M : Model F) : Prop :=
  (Necessary (F := F) (fun (w_0 : F.World) => (¬ (∃ x_20 : F.Entity, (M.P_9 w_0 x_20)))))

/-- مقدمة: [تأييد الرسول بالمعجزة] (matn.mntq) -/
def premise_15 {F : KripkeFrame} (M : Model F) : Prop :=
  (Necessary (F := F) (fun (w_0 : F.World) => (M.P_10 w_0 M.e_1)))

/-- مقدمة: [دلالة المعجزة على الصدق] (matn.mntq) -/
def premise_16 {F : KripkeFrame} (M : Model F) : Prop :=
  (Necessary (F := F) (fun (w_0 : F.World) => (∀ x_23 : F.Entity, ((M.P_10 w_0 x_23) → (M.P_11 w_0 x_23)))))

/-- مقدمة: [قدرة الواجب تستلزم العلم] (sharh.mntq) -/
def premise_17 {F : KripkeFrame} (M : Model F) : Prop :=
  (Necessary (F := F) (fun (w_0 : F.World) => (∀ x_24 : F.Entity, ((M.P_7 w_0 x_24) → (M.P_12 w_0 x_24)))))

/-- مقدمة: [فرض وجوب العالم باطل] (sharh.mntq) -/
def premise_18 {F : KripkeFrame} (M : Model F) : Prop :=
  (Necessary (F := F) (fun (w_0 : F.World) => (¬ (M.P_1 w_0 M.e_0))))

/-- دعوى: [إثبات الواجب] (matn.mntq) -/
def claim_0 {F : KripkeFrame} (M : Model F) : Prop :=
  (Necessary (F := F) (fun (w_0 : F.World) => (∃ x_9 : F.Entity, (M.P_1 w_0 x_9))))

/-- دعوى: [تنزيه الواجب عن التركيب] (matn.mntq) -/
def claim_1 {F : KripkeFrame} (M : Model F) : Prop :=
  (Necessary (F := F) (fun (w_0 : F.World) => (∀ x_13 : F.Entity, ((M.P_1 w_0 x_13) → (¬ (M.P_5 w_0 x_13))))))

/-- دعوى: [الوحدانية] (matn.mntq) -/
def claim_2 {F : KripkeFrame} (M : Model F) : Prop :=
  (Necessary (F := F) (fun (w_0 : F.World) => (∀ x_21 : F.Entity, (∀ x_22 : F.Entity, (((M.P_1 w_0 x_21) ∧ (M.P_1 w_0 x_22)) → (x_21 = x_22))))))

/-- دعوى: [صدق الرسول] (matn.mntq) -/
def claim_3 {F : KripkeFrame} (M : Model F) : Prop :=
  (Necessary (F := F) (fun (w_0 : F.World) => (M.P_11 w_0 M.e_1)))

/-- دعوى: [علم الواجب] (sharh.mntq) -/
def claim_4 {F : KripkeFrame} (M : Model F) : Prop :=
  (Necessary (F := F) (fun (w_0 : F.World) => (∀ x_25 : F.Entity, ((M.P_1 w_0 x_25) → (M.P_12 w_0 x_25)))))

/-- دعوى: [بطلان تركيب الواجب بالخلف] (sharh.mntq) -/
def claim_5 {F : KripkeFrame} (M : Model F) : Prop :=
  (Necessary (F := F) (fun (w_0 : F.World) => (∀ x_26 : F.Entity, ((M.P_1 w_0 x_26) → (¬ (M.P_5 w_0 x_26))))))

def consistencyModel : Model (finiteFrame 1 2 (by decide) (by decide)) where
  e_0 := ⟨1, by decide⟩
  e_1 := ⟨1, by decide⟩
  P_0 := fun w x => ((w.val == 0 && x.val == 0) || (w.val == 0 && x.val == 1)) = true
  P_1 := fun w x => ((w.val == 0 && x.val == 0)) = true
  P_2 := fun w x => ((w.val == 0 && x.val == 1)) = true
  P_3 := fun w x => (false) = true
  P_4 := fun w x => ((w.val == 0 && x.val == 0) || (w.val == 0 && x.val == 1)) = true
  P_5 := fun w x => (false) = true
  P_6 := fun w x => (false) = true
  P_7 := fun w x => ((w.val == 0 && x.val == 0) || (w.val == 0 && x.val == 1)) = true
  P_8 := fun w x => (false) = true
  P_9 := fun w x => (false) = true
  P_10 := fun w x => ((w.val == 0 && x.val == 0) || (w.val == 0 && x.val == 1)) = true
  P_11 := fun w x => ((w.val == 0 && x.val == 0) || (w.val == 0 && x.val == 1)) = true
  P_12 := fun w x => ((w.val == 0 && x.val == 0) || (w.val == 0 && x.val == 1)) = true
  R_0 := fun w x y => ((w.val == 0 && x.val == 1 && y.val == 0)) = true
  R_1 := fun w x y => ((w.val == 0 && x.val == 0 && y.val == 0) || (w.val == 0 && x.val == 0 && y.val == 1) || (w.val == 0 && x.val == 1 && y.val == 0) || (w.val == 0 && x.val == 1 && y.val == 1)) = true

/-- بوابة الاتساق الإلزامية (فحص الاتساق): المقدمات متسقة ولها نموذج كريبكي منتهٍ متحقق. -/
theorem premises_consistent :
    ∃ (F : KripkeFrame) (M : Model F), premise_0 M ∧ premise_1 M ∧ premise_2 M ∧ premise_3 M ∧ premise_4 M ∧ premise_5 M ∧ premise_6 M ∧ premise_7 M ∧ premise_8 M ∧ premise_9 M ∧ premise_10 M ∧ premise_11 M ∧ premise_12 M ∧ premise_13 M ∧ premise_14 M ∧ premise_15 M ∧ premise_16 M ∧ premise_17 M ∧ premise_18 M := by
  refine ⟨finiteFrame 1 2 (by decide) (by decide), consistencyModel, ?_⟩
  simp only [consistencyModel, finiteFrame, premise_0, premise_1, premise_2, premise_3, premise_4, premise_5, premise_6, premise_7, premise_8, premise_9, premise_10, premise_11, premise_12, premise_13, premise_14, premise_15, premise_16, premise_17, premise_18, Necessary, Perpetual, GeneralPossible, SpecialPossible, Actual, Impossible]
  repeat' apply And.intro
  all_goals decide

/-- إثبات اللزوم الصوري للدعوى [إثبات الواجب] بناءً على المقدمات الصريحة المستعملة فقط. -/
theorem claim_0_valid {F : KripkeFrame} (M : Model F)
    (h_premise_4 : premise_4 M) -- [إمكان العالم]
    (h_premise_7 : premise_7 M) -- [انتهاء الممكن للواجب]
    : claim_0 M := by
  simp only [premise_4, premise_7, claim_0, Necessary, Perpetual, GeneralPossible, SpecialPossible, Actual, Impossible] at *
  classical
  have _w0 : F.World := F.w0
  obtain ⟨_e0⟩ := F.nonempty_entity
  first
  | { grind }
  | { by_contra _h_neg; simp only [Classical.not_forall, not_exists, Classical.not_imp, Classical.not_not] at *; first | { grind } | { aesop; done } }
  | { intro _w; try have _hb_0 := h_premise_4 _w; try have _hb_1 := h_premise_7 _w M.e_0; try have _hb_2 := h_premise_7 _w M.e_1; try have _hb_3 := h_premise_7 _w _e0; try clear h_premise_4; try clear h_premise_7; first | { aesop; done } | { grind } | { simp_all; first | { aesop; done } | { grind } } | { tauto } }
  | { aesop; done }
  | { tauto }

/-- إثبات اللزوم الصوري للدعوى [تنزيه الواجب عن التركيب] بناءً على المقدمات الصريحة المستعملة فقط. -/
theorem claim_1_valid {F : KripkeFrame} (M : Model F)
    (h_premise_8 : premise_8 M) -- [افتقار المركب]
    (h_premise_9 : premise_9 M) -- [إمكان المفتقر]
    (h_premise_10 : premise_10 M) -- [تباين الواجب والممكن]
    : claim_1 M := by
  simp only [premise_8, premise_9, premise_10, claim_1, Necessary, Perpetual, GeneralPossible, SpecialPossible, Actual, Impossible] at *
  classical
  have _w0 : F.World := F.w0
  obtain ⟨_e0⟩ := F.nonempty_entity
  first
  | { grind }
  | { by_contra _h_neg; simp only [Classical.not_forall, not_exists, Classical.not_imp, Classical.not_not] at *; first | { grind } | { aesop; done } }
  | { intro _w; try have _hb_0 := h_premise_8 _w M.e_0; try have _hb_1 := h_premise_8 _w M.e_1; try have _hb_2 := h_premise_8 _w _e0; try have _hb_3 := h_premise_9 _w M.e_0; try have _hb_4 := h_premise_9 _w M.e_1; try have _hb_5 := h_premise_9 _w _e0; try have _hb_6 := h_premise_10 _w M.e_0; try have _hb_7 := h_premise_10 _w M.e_1; try have _hb_8 := h_premise_10 _w _e0; try clear h_premise_8; try clear h_premise_9; try clear h_premise_10; first | { aesop; done } | { grind } | { simp_all; first | { aesop; done } | { grind } } | { tauto } }
  | { aesop; done }
  | { tauto }

/-- إثبات اللزوم الصوري للدعوى [الوحدانية] بناءً على المقدمات الصريحة المستعملة فقط. -/
theorem claim_2_valid {F : KripkeFrame} (M : Model F)
    (h_premise_12 : premise_12 M) -- [تعدد الواجب وتعدد الإرادة]
    (h_premise_13 : premise_13 M) -- [مخالفة الإرادتين بالإمكان]
    (h_premise_14 : premise_14 M) -- [استحالة التمانع]
    : claim_2 M := by
  simp only [premise_12, premise_13, premise_14, claim_2, Necessary, Perpetual, GeneralPossible, SpecialPossible, Actual, Impossible] at *
  classical
  have _w0 : F.World := F.w0
  obtain ⟨_e0⟩ := F.nonempty_entity
  first
  | { grind }
  | { by_contra _h_neg; simp only [Classical.not_forall, not_exists, Classical.not_imp, Classical.not_not] at *; first | { grind } | { aesop; done } }
  | { intro _w; try have _hb_0 := h_premise_12 _w; try have _hb_1 := h_premise_13 _w; try have _hb_2 := h_premise_14 _w; try clear h_premise_12; try clear h_premise_13; try clear h_premise_14; first | { aesop; done } | { grind } | { simp_all; first | { aesop; done } | { grind } } | { tauto } }
  | { aesop; done }
  | { tauto }

/-- إثبات اللزوم الصوري للدعوى [صدق الرسول] بناءً على المقدمات الصريحة المستعملة فقط. -/
theorem claim_3_valid {F : KripkeFrame} (M : Model F)
    (h_premise_15 : premise_15 M) -- [تأييد الرسول بالمعجزة]
    (h_premise_16 : premise_16 M) -- [دلالة المعجزة على الصدق]
    : claim_3 M := by
  simp only [premise_15, premise_16, claim_3, Necessary, Perpetual, GeneralPossible, SpecialPossible, Actual, Impossible] at *
  classical
  have _w0 : F.World := F.w0
  obtain ⟨_e0⟩ := F.nonempty_entity
  first
  | { grind }
  | { by_contra _h_neg; simp only [Classical.not_forall, not_exists, Classical.not_imp, Classical.not_not] at *; first | { grind } | { aesop; done } }
  | { intro _w; try have _hb_0 := h_premise_15 _w; try have _hb_1 := h_premise_16 _w M.e_0; try have _hb_2 := h_premise_16 _w M.e_1; try have _hb_3 := h_premise_16 _w _e0; try clear h_premise_15; try clear h_premise_16; first | { aesop; done } | { grind } | { simp_all; first | { aesop; done } | { grind } } | { tauto } }
  | { aesop; done }
  | { tauto }

/-- إثبات اللزوم الصوري للدعوى [علم الواجب] بناءً على المقدمات الصريحة المستعملة فقط. -/
theorem claim_4_valid {F : KripkeFrame} (M : Model F)
    (h_premise_11 : premise_11 M) -- [شمول القدرة]
    (h_premise_17 : premise_17 M) -- [قدرة الواجب تستلزم العلم]
    : claim_4 M := by
  simp only [premise_11, premise_17, claim_4, Necessary, Perpetual, GeneralPossible, SpecialPossible, Actual, Impossible] at *
  classical
  have _w0 : F.World := F.w0
  obtain ⟨_e0⟩ := F.nonempty_entity
  first
  | { grind }
  | { by_contra _h_neg; simp only [Classical.not_forall, not_exists, Classical.not_imp, Classical.not_not] at *; first | { grind } | { aesop; done } }
  | { intro _w; try have _hb_0 := h_premise_11 _w M.e_0; try have _hb_1 := h_premise_11 _w M.e_1; try have _hb_2 := h_premise_11 _w _e0; try have _hb_3 := h_premise_17 _w M.e_0; try have _hb_4 := h_premise_17 _w M.e_1; try have _hb_5 := h_premise_17 _w _e0; try clear h_premise_11; try clear h_premise_17; first | { aesop; done } | { grind } | { simp_all; first | { aesop; done } | { grind } } | { tauto } }
  | { aesop; done }
  | { tauto }

/-- إثبات اللزوم الصوري للدعوى [بطلان تركيب الواجب بالخلف] بناءً على المقدمات الصريحة المستعملة فقط. -/
theorem claim_5_valid {F : KripkeFrame} (M : Model F)
    (h_premise_8 : premise_8 M) -- [افتقار المركب]
    (h_premise_9 : premise_9 M) -- [إمكان المفتقر]
    (h_premise_10 : premise_10 M) -- [تباين الواجب والممكن]
    : claim_5 M := by
  simp only [premise_8, premise_9, premise_10, claim_5, Necessary, Perpetual, GeneralPossible, SpecialPossible, Actual, Impossible] at *
  classical
  have _w0 : F.World := F.w0
  obtain ⟨_e0⟩ := F.nonempty_entity
  first
  | { grind }
  | { by_contra _h_neg; simp only [Classical.not_forall, not_exists, Classical.not_imp, Classical.not_not] at *; first | { grind } | { aesop; done } }
  | { intro _w; try have _hb_0 := h_premise_8 _w M.e_0; try have _hb_1 := h_premise_8 _w M.e_1; try have _hb_2 := h_premise_8 _w _e0; try have _hb_3 := h_premise_9 _w M.e_0; try have _hb_4 := h_premise_9 _w M.e_1; try have _hb_5 := h_premise_9 _w _e0; try have _hb_6 := h_premise_10 _w M.e_0; try have _hb_7 := h_premise_10 _w M.e_1; try have _hb_8 := h_premise_10 _w _e0; try clear h_premise_8; try clear h_premise_9; try clear h_premise_10; first | { aesop; done } | { grind } | { simp_all; first | { aesop; done } | { grind } } | { tauto } }
  | { aesop; done }
  | { tauto }

end Razi.Texts.SanusiUmmAlBarahin.Sharh

-- Epistemic Axiom Audit (#print axioms)
#print axioms Razi.Texts.SanusiUmmAlBarahin.Sharh.premises_consistent
#print axioms Razi.Texts.SanusiUmmAlBarahin.Sharh.claim_0_valid
#print axioms Razi.Texts.SanusiUmmAlBarahin.Sharh.claim_1_valid
#print axioms Razi.Texts.SanusiUmmAlBarahin.Sharh.claim_2_valid
#print axioms Razi.Texts.SanusiUmmAlBarahin.Sharh.claim_3_valid
#print axioms Razi.Texts.SanusiUmmAlBarahin.Sharh.claim_4_valid
#print axioms Razi.Texts.SanusiUmmAlBarahin.Sharh.claim_5_valid
