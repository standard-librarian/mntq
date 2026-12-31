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
# `Razi.Texts.SanusiUmmAlBarahin.Hashiya`

- **الكتاب:** حاشية الدسوقي والباجوري على أم البراهين
- **المصنّف:** الإمام محمد بن أحمد الدسوقي والشيخ إبراهيم الباجوري
- **المتن:** أم البراهين
- **الشرح:** شرح العقيدة الصغرى ( أم البراهين )
- **الحاشية:** حاشية الدسوقي والباجوري
- **الإطار الموجه:** `S5` (إطار S5 (الضرورة العقلية السينوية–الرازية))

**Epistemic Notice:** Formal validity verified relative to explicit premise hypotheses and modal frame assumptions below. Zero `sorry`, zero custom global `axiom`s.
-/

namespace Razi.Texts.SanusiUmmAlBarahin.Hashiya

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
  /-- مفهوم: مقترن بالتحدي -/
  P_13 : Concept F
  /-- علاقة: محتاج إلى -/
  R_0 : Relation F
  /-- علاقة: ينتهي إلى -/
  R_1 : Relation F
  /-- علاقة: ينتهي بسلسلة متناهية إلى -/
  R_2 : Relation F

/-- مقدمة: [تصريح ذات: العالم من موجود] (matn.mntq) -/
def premise_0 {F : KripkeFrame} (M : Model F) : Prop :=
  (NecessaryAt F F.w0 (fun (w_0 : F.World) => (M.P_0 w_0 M.e_0)))

/-- مقدمة: [تصريح ذات: الرسول من موجود] (matn.mntq) -/
def premise_1 {F : KripkeFrame} (M : Model F) : Prop :=
  (NecessaryAt F F.w0 (fun (w_0 : F.World) => (M.P_0 w_0 M.e_1)))

/-- تقسيم: [حصر القسمة العقلية] (matn.mntq) -/
def premise_2 {F : KripkeFrame} (M : Model F) : Prop :=
  (NecessaryAt F F.w0 (fun (w_0 : F.World) => (∀ x_0 : F.Entity, ((M.P_0 w_0 x_0) → (((M.P_1 w_0 x_0) ∨ (M.P_2 w_0 x_0)) ∧ (¬ ((M.P_1 w_0 x_0) ∧ (M.P_2 w_0 x_0))))))))

/-- مقدمة: [انتفاء المستحيل] (matn.mntq) -/
def premise_3 {F : KripkeFrame} (M : Model F) : Prop :=
  (NecessaryAt F F.w0 (fun (w_0 : F.World) => (¬ (∃ x_1 : F.Entity, (M.P_3 w_0 x_1)))))

/-- مقدمة: [إمكان العالم] (matn.mntq) -/
def premise_4 {F : KripkeFrame} (M : Model F) : Prop :=
  (NecessaryAt F F.w0 (fun (w_0 : F.World) => (M.P_2 w_0 M.e_0)))

/-- مقدمة: [افتقار الممكن] (matn.mntq) -/
def premise_5 {F : KripkeFrame} (M : Model F) : Prop :=
  (NecessaryAt F F.w0 (fun (w_0 : F.World) => (∀ x_2 : F.Entity, ((M.P_2 w_0 x_2) → (∃ x_3 : F.Entity, ((M.P_4 w_0 x_3) ∧ ((M.R_0 w_0 x_2 x_3) ∧ (¬ (x_3 = x_2)))))))))

/-- قاعدة علاقة: [لا انعكاس الاحتياج] (matn.mntq) -/
def premise_6 {F : KripkeFrame} (M : Model F) : Prop :=
  (NecessaryAt F F.w0 (fun (w_0 : F.World) => (∀ x_4 : F.Entity, (¬ (M.R_0 w_0 x_4 x_4)))))

/-- مقدمة: [انتهاء الممكن للواجب] (matn.mntq) -/
def premise_7 {F : KripkeFrame} (M : Model F) : Prop :=
  (NecessaryAt F F.w0 (fun (w_0 : F.World) => (∀ x_7 : F.Entity, ((M.P_2 w_0 x_7) → (∃ x_8 : F.Entity, ((M.P_1 w_0 x_8) ∧ (M.R_1 w_0 x_7 x_8)))))))

/-- مقدمة: [افتقار المركب] (matn.mntq) -/
def premise_8 {F : KripkeFrame} (M : Model F) : Prop :=
  (NecessaryAt F F.w0 (fun (w_0 : F.World) => (∀ x_10 : F.Entity, ((M.P_5 w_0 x_10) → (M.P_6 w_0 x_10)))))

/-- مقدمة: [إمكان المفتقر] (matn.mntq) -/
def premise_9 {F : KripkeFrame} (M : Model F) : Prop :=
  (NecessaryAt F F.w0 (fun (w_0 : F.World) => (∀ x_11 : F.Entity, ((M.P_6 w_0 x_11) → (M.P_2 w_0 x_11)))))

/-- مقدمة: [تباين الواجب والممكن] (matn.mntq) -/
def premise_10 {F : KripkeFrame} (M : Model F) : Prop :=
  (NecessaryAt F F.w0 (fun (w_0 : F.World) => (∀ x_12 : F.Entity, ((M.P_1 w_0 x_12) → (¬ (M.P_2 w_0 x_12))))))

/-- مقدمة: [شمول القدرة] (matn.mntq) -/
def premise_11 {F : KripkeFrame} (M : Model F) : Prop :=
  (NecessaryAt F F.w0 (fun (w_0 : F.World) => (∀ x_14 : F.Entity, ((M.P_1 w_0 x_14) → (M.P_7 w_0 x_14)))))

/-- مقدمة: [تعدد الواجب وتعدد الإرادة] (matn.mntq) -/
def premise_12 {F : KripkeFrame} (M : Model F) : Prop :=
  ((¬ (NecessaryAt F F.w0 (fun (w_0 : F.World) => (∀ x_15 : F.Entity, (∀ x_16 : F.Entity, (((M.P_1 w_0 x_15) ∧ (M.P_1 w_0 x_16)) → (x_15 = x_16))))))) → (NecessaryAt F F.w0 (fun (w_1 : F.World) => (NecessaryAt F w_1 (fun (w_2 : F.World) => (∃ x_17 : F.Entity, (M.P_8 w_2 x_17)))))))

/-- مقدمة: [مخالفة الإرادتين بالإمكان] (matn.mntq) -/
def premise_13 {F : KripkeFrame} (M : Model F) : Prop :=
  ((NecessaryAt F F.w0 (fun (w_0 : F.World) => (∃ x_18 : F.Entity, (M.P_8 w_0 x_18)))) → (NecessaryAt F F.w0 (fun (w_1 : F.World) => (GeneralPossibleAt F w_1 (fun (w_2 : F.World) => (∃ x_19 : F.Entity, (M.P_9 w_2 x_19)))))))

/-- مقدمة: [استحالة التمانع] (matn.mntq) -/
def premise_14 {F : KripkeFrame} (M : Model F) : Prop :=
  (NecessaryAt F F.w0 (fun (w_0 : F.World) => (¬ (∃ x_20 : F.Entity, (M.P_9 w_0 x_20)))))

/-- مقدمة: [تأييد الرسول بالمعجزة] (matn.mntq) -/
def premise_15 {F : KripkeFrame} (M : Model F) : Prop :=
  (NecessaryAt F F.w0 (fun (w_0 : F.World) => (M.P_10 w_0 M.e_1)))

/-- مقدمة: [دلالة المعجزة على الصدق] (matn.mntq) -/
def premise_16 {F : KripkeFrame} (M : Model F) : Prop :=
  (NecessaryAt F F.w0 (fun (w_0 : F.World) => (∀ x_23 : F.Entity, ((M.P_10 w_0 x_23) → (M.P_11 w_0 x_23)))))

/-- مقدمة: [قدرة الواجب تستلزم العلم] (sharh.mntq) -/
def premise_17 {F : KripkeFrame} (M : Model F) : Prop :=
  (NecessaryAt F F.w0 (fun (w_0 : F.World) => (∀ x_24 : F.Entity, ((M.P_7 w_0 x_24) → (M.P_12 w_0 x_24)))))

/-- مقدمة: [فرض وجوب العالم باطل] (sharh.mntq) -/
def premise_18 {F : KripkeFrame} (M : Model F) : Prop :=
  (NecessaryAt F F.w0 (fun (w_0 : F.World) => (¬ (M.P_1 w_0 M.e_0))))

/-- مقدمة: [اقتران المعجزة بالتحدي] (hashiya.mntq) -/
def premise_19 {F : KripkeFrame} (M : Model F) : Prop :=
  (NecessaryAt F F.w0 (fun (w_0 : F.World) => ((M.P_10 w_0 M.e_1) ∧ (M.P_13 w_0 M.e_1))))

/-- دعوى: [إثبات الواجب] (matn.mntq) -/
def claim_0 {F : KripkeFrame} (M : Model F) : Prop :=
  (NecessaryAt F F.w0 (fun (w_0 : F.World) => (∃ x_9 : F.Entity, (M.P_1 w_0 x_9))))

/-- دعوى: [تنزيه الواجب عن التركيب] (matn.mntq) -/
def claim_1 {F : KripkeFrame} (M : Model F) : Prop :=
  (NecessaryAt F F.w0 (fun (w_0 : F.World) => (∀ x_13 : F.Entity, ((M.P_1 w_0 x_13) → (¬ (M.P_5 w_0 x_13))))))

/-- دعوى: [الوحدانية] (matn.mntq) -/
def claim_2 {F : KripkeFrame} (M : Model F) : Prop :=
  (NecessaryAt F F.w0 (fun (w_0 : F.World) => (∀ x_21 : F.Entity, (∀ x_22 : F.Entity, (((M.P_1 w_0 x_21) ∧ (M.P_1 w_0 x_22)) → (x_21 = x_22))))))

/-- دعوى: [صدق الرسول] (matn.mntq) -/
def claim_3 {F : KripkeFrame} (M : Model F) : Prop :=
  (NecessaryAt F F.w0 (fun (w_0 : F.World) => (M.P_11 w_0 M.e_1)))

/-- دعوى: [علم الواجب] (sharh.mntq) -/
def claim_4 {F : KripkeFrame} (M : Model F) : Prop :=
  (NecessaryAt F F.w0 (fun (w_0 : F.World) => (∀ x_25 : F.Entity, ((M.P_1 w_0 x_25) → (M.P_12 w_0 x_25)))))

/-- دعوى: [بطلان تركيب الواجب بالخلف] (sharh.mntq) -/
def claim_5 {F : KripkeFrame} (M : Model F) : Prop :=
  (NecessaryAt F F.w0 (fun (w_0 : F.World) => (∀ x_26 : F.Entity, ((M.P_1 w_0 x_26) → (¬ (M.P_5 w_0 x_26))))))

def consistencyFrame : KripkeFrame :=
  finiteFrame 1 2 (by decide) (by decide)
    (fun w1 w2 => (w1.val == 0 && w2.val == 0))
    (fun w1 w2 => (w1.val == 0 && w2.val == 0))
    (by decide) (by decide)

def consistencyModel : Model consistencyFrame where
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
  P_13 := fun w x => ((w.val == 0 && x.val == 0) || (w.val == 0 && x.val == 1)) = true
  R_0 := fun w x y => ((w.val == 0 && x.val == 1 && y.val == 0)) = true
  R_1 := fun w x y => ((w.val == 0 && x.val == 0 && y.val == 0) || (w.val == 0 && x.val == 0 && y.val == 1) || (w.val == 0 && x.val == 1 && y.val == 0) || (w.val == 0 && x.val == 1 && y.val == 1)) = true
  R_2 := fun w x y => (false) = true

/-- بوابة الاتساق الإلزامية (فحص الاتساق): المقدمات متسقة ولها نموذج كريبكي منتهٍ متحقق في الإطار المحدد. -/
theorem premises_consistent :
    ∃ (F : KripkeFrame) (_ : FrameS5 F) (M : Model F), premise_0 M ∧ premise_1 M ∧ premise_2 M ∧ premise_3 M ∧ premise_4 M ∧ premise_5 M ∧ premise_6 M ∧ premise_7 M ∧ premise_8 M ∧ premise_9 M ∧ premise_10 M ∧ premise_11 M ∧ premise_12 M ∧ premise_13 M ∧ premise_14 M ∧ premise_15 M ∧ premise_16 M ∧ premise_17 M ∧ premise_18 M ∧ premise_19 M := by
  refine ⟨consistencyFrame, ⟨by dsimp [consistencyFrame, finiteFrame]; decide⟩, consistencyModel, ?_⟩
  simp only [consistencyModel, consistencyFrame, finiteFrame, premise_0, premise_1, premise_2, premise_3, premise_4, premise_5, premise_6, premise_7, premise_8, premise_9, premise_10, premise_11, premise_12, premise_13, premise_14, premise_15, premise_16, premise_17, premise_18, premise_19, NecessaryAt, Necessary, PerpetualAt, Perpetual, GeneralPossibleAt, GeneralPossible, SpecialPossible, Actual, Impossible]
  repeat' apply And.intro
  all_goals decide

/-- إثبات اللزوم الصوري للدعوى [إثبات الواجب] بناءً على الإطار `S5` والمقدمات الصريحة المستعملة فقط. -/
theorem claim_0_valid {F : KripkeFrame} (M : Model F)
    (hFrame : FrameS5 F)
    (h_premise_4 : premise_4 M) -- [إمكان العالم]
    (h_premise_7 : premise_7 M) -- [انتهاء الممكن للواجب]
    : claim_0 M := by
  simp only [premise_4, premise_7, claim_0, NecessaryAt, Necessary, PerpetualAt, Perpetual, GeneralPossibleAt, GeneralPossible, SpecialPossible, Actual, Impossible] at *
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
  | { intro _w; try have _hb_0 := h_premise_4 _w; try have _hb_1 := h_premise_7 _w M.e_0; try have _hb_2 := h_premise_7 _w M.e_1; try have _hb_3 := h_premise_7 _w _e0; try clear h_premise_4; try clear h_premise_7; first | { aesop; done } | { grind } | { simp_all; first | { aesop; done } | { grind } } | { tauto } }
  | { aesop; done }
  | { tauto }

/-- إثبات اللزوم الصوري للدعوى [تنزيه الواجب عن التركيب] بناءً على الإطار `S5` والمقدمات الصريحة المستعملة فقط. -/
theorem claim_1_valid {F : KripkeFrame} (M : Model F)
    (hFrame : FrameS5 F)
    (h_premise_8 : premise_8 M) -- [افتقار المركب]
    (h_premise_9 : premise_9 M) -- [إمكان المفتقر]
    (h_premise_10 : premise_10 M) -- [تباين الواجب والممكن]
    : claim_1 M := by
  simp only [premise_8, premise_9, premise_10, claim_1, NecessaryAt, Necessary, PerpetualAt, Perpetual, GeneralPossibleAt, GeneralPossible, SpecialPossible, Actual, Impossible] at *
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
  | { intro _w; try have _hb_0 := h_premise_8 _w M.e_0; try have _hb_1 := h_premise_8 _w M.e_1; try have _hb_2 := h_premise_8 _w _e0; try have _hb_3 := h_premise_9 _w M.e_0; try have _hb_4 := h_premise_9 _w M.e_1; try have _hb_5 := h_premise_9 _w _e0; try have _hb_6 := h_premise_10 _w M.e_0; try have _hb_7 := h_premise_10 _w M.e_1; try have _hb_8 := h_premise_10 _w _e0; try clear h_premise_8; try clear h_premise_9; try clear h_premise_10; first | { aesop; done } | { grind } | { simp_all; first | { aesop; done } | { grind } } | { tauto } }
  | { aesop; done }
  | { tauto }

/-- إثبات اللزوم الصوري للدعوى [الوحدانية] بناءً على الإطار `S5` والمقدمات الصريحة المستعملة فقط. -/
theorem claim_2_valid {F : KripkeFrame} (M : Model F)
    (hFrame : FrameS5 F)
    (h_premise_12 : premise_12 M) -- [تعدد الواجب وتعدد الإرادة]
    (h_premise_13 : premise_13 M) -- [مخالفة الإرادتين بالإمكان]
    (h_premise_14 : premise_14 M) -- [استحالة التمانع]
    : claim_2 M := by
  simp only [premise_12, premise_13, premise_14, claim_2, NecessaryAt, Necessary, PerpetualAt, Perpetual, GeneralPossibleAt, GeneralPossible, SpecialPossible, Actual, Impossible] at *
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
  | { intro _w; try have _hb_0 := h_premise_12 _w; try have _hb_1 := h_premise_13 _w; try have _hb_2 := h_premise_14 _w; try clear h_premise_12; try clear h_premise_13; try clear h_premise_14; first | { aesop; done } | { grind } | { simp_all; first | { aesop; done } | { grind } } | { tauto } }
  | { aesop; done }
  | { tauto }

/-- إثبات اللزوم الصوري للدعوى [صدق الرسول] بناءً على الإطار `S5` والمقدمات الصريحة المستعملة فقط. -/
theorem claim_3_valid {F : KripkeFrame} (M : Model F)
    (hFrame : FrameS5 F)
    (h_premise_15 : premise_15 M) -- [تأييد الرسول بالمعجزة]
    (h_premise_16 : premise_16 M) -- [دلالة المعجزة على الصدق]
    : claim_3 M := by
  simp only [premise_15, premise_16, claim_3, NecessaryAt, Necessary, PerpetualAt, Perpetual, GeneralPossibleAt, GeneralPossible, SpecialPossible, Actual, Impossible] at *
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
  | { intro _w; try have _hb_0 := h_premise_15 _w; try have _hb_1 := h_premise_16 _w M.e_0; try have _hb_2 := h_premise_16 _w M.e_1; try have _hb_3 := h_premise_16 _w _e0; try clear h_premise_15; try clear h_premise_16; first | { aesop; done } | { grind } | { simp_all; first | { aesop; done } | { grind } } | { tauto } }
  | { aesop; done }
  | { tauto }

/-- إثبات اللزوم الصوري للدعوى [علم الواجب] بناءً على الإطار `S5` والمقدمات الصريحة المستعملة فقط. -/
theorem claim_4_valid {F : KripkeFrame} (M : Model F)
    (hFrame : FrameS5 F)
    (h_premise_11 : premise_11 M) -- [شمول القدرة]
    (h_premise_17 : premise_17 M) -- [قدرة الواجب تستلزم العلم]
    : claim_4 M := by
  simp only [premise_11, premise_17, claim_4, NecessaryAt, Necessary, PerpetualAt, Perpetual, GeneralPossibleAt, GeneralPossible, SpecialPossible, Actual, Impossible] at *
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
  | { intro _w; try have _hb_0 := h_premise_11 _w M.e_0; try have _hb_1 := h_premise_11 _w M.e_1; try have _hb_2 := h_premise_11 _w _e0; try have _hb_3 := h_premise_17 _w M.e_0; try have _hb_4 := h_premise_17 _w M.e_1; try have _hb_5 := h_premise_17 _w _e0; try clear h_premise_11; try clear h_premise_17; first | { aesop; done } | { grind } | { simp_all; first | { aesop; done } | { grind } } | { tauto } }
  | { aesop; done }
  | { tauto }

/-- إثبات اللزوم الصوري للدعوى [بطلان تركيب الواجب بالخلف] بناءً على الإطار `S5` والمقدمات الصريحة المستعملة فقط. -/
theorem claim_5_valid {F : KripkeFrame} (M : Model F)
    (hFrame : FrameS5 F)
    (h_premise_8 : premise_8 M) -- [افتقار المركب]
    (h_premise_9 : premise_9 M) -- [إمكان المفتقر]
    (h_premise_10 : premise_10 M) -- [تباين الواجب والممكن]
    : claim_5 M := by
  simp only [premise_8, premise_9, premise_10, claim_5, NecessaryAt, Necessary, PerpetualAt, Perpetual, GeneralPossibleAt, GeneralPossible, SpecialPossible, Actual, Impossible] at *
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
  | { intro _w; try have _hb_0 := h_premise_8 _w M.e_0; try have _hb_1 := h_premise_8 _w M.e_1; try have _hb_2 := h_premise_8 _w _e0; try have _hb_3 := h_premise_9 _w M.e_0; try have _hb_4 := h_premise_9 _w M.e_1; try have _hb_5 := h_premise_9 _w _e0; try have _hb_6 := h_premise_10 _w M.e_0; try have _hb_7 := h_premise_10 _w M.e_1; try have _hb_8 := h_premise_10 _w _e0; try clear h_premise_8; try clear h_premise_9; try clear h_premise_10; first | { aesop; done } | { grind } | { simp_all; first | { aesop; done } | { grind } } | { tauto } }
  | { aesop; done }
  | { tauto }

def man_frame_9 : KripkeFrame :=
  finiteFrame 1 2 (by decide) (by decide)
    (fun w1 w2 => (w1.val == 0 && w2.val == 0))
    (fun w1 w2 => (w1.val == 0 && w2.val == 0))
    (by decide) (by decide)

def man_countermodel_9 : Model man_frame_9 where
  e_0 := ⟨1, by decide⟩
  e_1 := ⟨0, by decide⟩
  P_0 := fun w x => ((w.val == 0 && x.val == 0) || (w.val == 0 && x.val == 1)) = true
  P_1 := fun w x => (false) = true
  P_2 := fun w x => ((w.val == 0 && x.val == 0) || (w.val == 0 && x.val == 1)) = true
  P_3 := fun w x => (false) = true
  P_4 := fun w x => ((w.val == 0 && x.val == 0) || (w.val == 0 && x.val == 1)) = true
  P_5 := fun w x => (false) = true
  P_6 := fun w x => (false) = true
  P_7 := fun w x => (false) = true
  P_8 := fun w x => (false) = true
  P_9 := fun w x => (false) = true
  P_10 := fun w x => ((w.val == 0 && x.val == 0) || (w.val == 0 && x.val == 1)) = true
  P_11 := fun w x => ((w.val == 0 && x.val == 0) || (w.val == 0 && x.val == 1)) = true
  P_12 := fun w x => (false) = true
  P_13 := fun w x => ((w.val == 0 && x.val == 0) || (w.val == 0 && x.val == 1)) = true
  R_0 := fun w x y => ((w.val == 0 && x.val == 0 && y.val == 1) || (w.val == 0 && x.val == 1 && y.val == 0)) = true
  R_1 := fun w x y => (false) = true
  R_2 := fun w x y => (false) = true

/-- سند المنع على المقدمة [انتهاء الممكن للواجب] عن الدعوى [إثبات الواجب]: نموذج كريبكي منتهٍ متحقق في نواة Lean 4. -/
theorem man_sanad_9 :
    ∃ (F : KripkeFrame) (_ : FrameS5 F) (M : Model F), (premise_0 M ∧ premise_1 M ∧ premise_2 M ∧ premise_3 M ∧ premise_4 M ∧ premise_5 M ∧ premise_6 M ∧ premise_8 M ∧ premise_9 M ∧ premise_10 M ∧ premise_11 M ∧ premise_12 M ∧ premise_13 M ∧ premise_14 M ∧ premise_15 M ∧ premise_16 M ∧ premise_17 M ∧ premise_18 M ∧ premise_19 M) ∧ ¬ claim_0 M := by
  refine ⟨man_frame_9, ⟨by dsimp [man_frame_9, finiteFrame]; decide⟩, man_countermodel_9, ?_⟩
  simp only [man_countermodel_9, man_frame_9, finiteFrame, premise_0, premise_1, premise_2, premise_3, premise_4, premise_5, premise_6, premise_8, premise_9, premise_10, premise_11, premise_12, premise_13, premise_14, premise_15, premise_16, premise_17, premise_18, premise_19, claim_0, NecessaryAt, Necessary, PerpetualAt, Perpetual, GeneralPossibleAt, GeneralPossible, SpecialPossible, Actual, Impossible]
  repeat' apply And.intro
  all_goals decide

def man_frame_11 : KripkeFrame :=
  finiteFrame 1 3 (by decide) (by decide)
    (fun w1 w2 => (w1.val == 0 && w2.val == 0))
    (fun w1 w2 => (w1.val == 0 && w2.val == 0))
    (by decide) (by decide)

def man_countermodel_11 : Model man_frame_11 where
  e_0 := ⟨1, by decide⟩
  e_1 := ⟨1, by decide⟩
  P_0 := fun w x => ((w.val == 0 && x.val == 0) || (w.val == 0 && x.val == 1) || (w.val == 0 && x.val == 2)) = true
  P_1 := fun w x => ((w.val == 0 && x.val == 0) || (w.val == 0 && x.val == 2)) = true
  P_2 := fun w x => ((w.val == 0 && x.val == 1)) = true
  P_3 := fun w x => (false) = true
  P_4 := fun w x => ((w.val == 0 && x.val == 0) || (w.val == 0 && x.val == 1) || (w.val == 0 && x.val == 2)) = true
  P_5 := fun w x => (false) = true
  P_6 := fun w x => (false) = true
  P_7 := fun w x => ((w.val == 0 && x.val == 0) || (w.val == 0 && x.val == 1) || (w.val == 0 && x.val == 2)) = true
  P_8 := fun w x => ((w.val == 0 && x.val == 0) || (w.val == 0 && x.val == 1) || (w.val == 0 && x.val == 2)) = true
  P_9 := fun w x => (false) = true
  P_10 := fun w x => ((w.val == 0 && x.val == 0) || (w.val == 0 && x.val == 1) || (w.val == 0 && x.val == 2)) = true
  P_11 := fun w x => ((w.val == 0 && x.val == 0) || (w.val == 0 && x.val == 1) || (w.val == 0 && x.val == 2)) = true
  P_12 := fun w x => ((w.val == 0 && x.val == 0) || (w.val == 0 && x.val == 1) || (w.val == 0 && x.val == 2)) = true
  P_13 := fun w x => ((w.val == 0 && x.val == 0) || (w.val == 0 && x.val == 1) || (w.val == 0 && x.val == 2)) = true
  R_0 := fun w x y => ((w.val == 0 && x.val == 1 && y.val == 0)) = true
  R_1 := fun w x y => ((w.val == 0 && x.val == 0 && y.val == 0) || (w.val == 0 && x.val == 0 && y.val == 1) || (w.val == 0 && x.val == 0 && y.val == 2) || (w.val == 0 && x.val == 1 && y.val == 0) || (w.val == 0 && x.val == 1 && y.val == 1) || (w.val == 0 && x.val == 1 && y.val == 2) || (w.val == 0 && x.val == 2 && y.val == 0) || (w.val == 0 && x.val == 2 && y.val == 1) || (w.val == 0 && x.val == 2 && y.val == 2)) = true
  R_2 := fun w x y => (false) = true

/-- سند المنع على المقدمة [مخالفة الإرادتين بالإمكان] عن الدعوى [الوحدانية]: نموذج كريبكي منتهٍ متحقق في نواة Lean 4. -/
theorem man_sanad_11 :
    ∃ (F : KripkeFrame) (_ : FrameS5 F) (M : Model F), (premise_0 M ∧ premise_1 M ∧ premise_2 M ∧ premise_3 M ∧ premise_4 M ∧ premise_5 M ∧ premise_6 M ∧ premise_7 M ∧ premise_8 M ∧ premise_9 M ∧ premise_10 M ∧ premise_11 M ∧ premise_12 M ∧ premise_14 M ∧ premise_15 M ∧ premise_16 M ∧ premise_17 M ∧ premise_18 M ∧ premise_19 M) ∧ ¬ claim_2 M := by
  refine ⟨man_frame_11, ⟨by dsimp [man_frame_11, finiteFrame]; decide⟩, man_countermodel_11, ?_⟩
  simp only [man_countermodel_11, man_frame_11, finiteFrame, premise_0, premise_1, premise_2, premise_3, premise_4, premise_5, premise_6, premise_7, premise_8, premise_9, premise_10, premise_11, premise_12, premise_14, premise_15, premise_16, premise_17, premise_18, premise_19, claim_2, NecessaryAt, Necessary, PerpetualAt, Perpetual, GeneralPossibleAt, GeneralPossible, SpecialPossible, Actual, Impossible]
  repeat' apply And.intro
  all_goals decide

def man_frame_13 : KripkeFrame :=
  finiteFrame 1 2 (by decide) (by decide)
    (fun w1 w2 => (w1.val == 0 && w2.val == 0))
    (fun w1 w2 => (w1.val == 0 && w2.val == 0))
    (by decide) (by decide)

def man_countermodel_13 : Model man_frame_13 where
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
  P_11 := fun w x => (false) = true
  P_12 := fun w x => ((w.val == 0 && x.val == 0) || (w.val == 0 && x.val == 1)) = true
  P_13 := fun w x => ((w.val == 0 && x.val == 0) || (w.val == 0 && x.val == 1)) = true
  R_0 := fun w x y => ((w.val == 0 && x.val == 1 && y.val == 0)) = true
  R_1 := fun w x y => ((w.val == 0 && x.val == 0 && y.val == 0) || (w.val == 0 && x.val == 0 && y.val == 1) || (w.val == 0 && x.val == 1 && y.val == 0) || (w.val == 0 && x.val == 1 && y.val == 1)) = true
  R_2 := fun w x y => (false) = true

/-- سند المنع على المقدمة [دلالة المعجزة على الصدق] عن الدعوى [صدق الرسول]: نموذج كريبكي منتهٍ متحقق في نواة Lean 4. -/
theorem man_sanad_13 :
    ∃ (F : KripkeFrame) (_ : FrameS5 F) (M : Model F), (premise_0 M ∧ premise_1 M ∧ premise_2 M ∧ premise_3 M ∧ premise_4 M ∧ premise_5 M ∧ premise_6 M ∧ premise_7 M ∧ premise_8 M ∧ premise_9 M ∧ premise_10 M ∧ premise_11 M ∧ premise_12 M ∧ premise_13 M ∧ premise_14 M ∧ premise_15 M ∧ premise_17 M ∧ premise_18 M ∧ premise_19 M) ∧ ¬ claim_3 M := by
  refine ⟨man_frame_13, ⟨by dsimp [man_frame_13, finiteFrame]; decide⟩, man_countermodel_13, ?_⟩
  simp only [man_countermodel_13, man_frame_13, finiteFrame, premise_0, premise_1, premise_2, premise_3, premise_4, premise_5, premise_6, premise_7, premise_8, premise_9, premise_10, premise_11, premise_12, premise_13, premise_14, premise_15, premise_17, premise_18, premise_19, claim_3, NecessaryAt, Necessary, PerpetualAt, Perpetual, GeneralPossibleAt, GeneralPossible, SpecialPossible, Actual, Impossible]
  repeat' apply And.intro
  all_goals decide

/-- قيد الحاشية (تقييد المقدمة [انتهاء الممكن للواجب]) -/
def taqyid_premise_10 {F : KripkeFrame} (M : Model F) : Prop :=
  (NecessaryAt F F.w0 (fun (w_0 : F.World) => (∀ x_27 : F.Entity, ((M.P_2 w_0 x_27) → (∃ x_28 : F.Entity, ((M.P_1 w_0 x_28) ∧ (M.R_2 w_0 x_27 x_28)))))))

def taqyid_frame_10 : KripkeFrame :=
  finiteFrame 1 2 (by decide) (by decide)
    (fun w1 w2 => (w1.val == 0 && w2.val == 0))
    (fun w1 w2 => (w1.val == 0 && w2.val == 0))
    (by decide) (by decide)

def taqyid_consistencyModel_10 : Model taqyid_frame_10 where
  e_0 := ⟨1, by decide⟩
  e_1 := ⟨0, by decide⟩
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
  P_10 := fun w x => ((w.val == 0 && x.val == 0)) = true
  P_11 := fun w x => ((w.val == 0 && x.val == 0) || (w.val == 0 && x.val == 1)) = true
  P_12 := fun w x => ((w.val == 0 && x.val == 0) || (w.val == 0 && x.val == 1)) = true
  P_13 := fun w x => ((w.val == 0 && x.val == 0) || (w.val == 0 && x.val == 1)) = true
  R_0 := fun w x y => ((w.val == 0 && x.val == 1 && y.val == 0)) = true
  R_1 := fun w x y => (false) = true
  R_2 := fun w x y => ((w.val == 0 && x.val == 0 && y.val == 0) || (w.val == 0 && x.val == 0 && y.val == 1) || (w.val == 0 && x.val == 1 && y.val == 0) || (w.val == 0 && x.val == 1 && y.val == 1)) = true

theorem taqyid_consistent_10 :
    ∃ (F : KripkeFrame) (_ : FrameS5 F) (M : Model F), premise_0 M ∧ premise_1 M ∧ premise_2 M ∧ premise_3 M ∧ premise_4 M ∧ premise_5 M ∧ premise_6 M ∧ premise_8 M ∧ premise_9 M ∧ premise_10 M ∧ premise_11 M ∧ premise_12 M ∧ premise_13 M ∧ premise_14 M ∧ premise_15 M ∧ premise_16 M ∧ premise_17 M ∧ premise_18 M ∧ premise_19 M ∧ taqyid_premise_10 M := by
  refine ⟨taqyid_frame_10, ⟨by dsimp [taqyid_frame_10, finiteFrame]; decide⟩, taqyid_consistencyModel_10, ?_⟩
  simp only [taqyid_consistencyModel_10, taqyid_frame_10, finiteFrame, premise_0, premise_1, premise_2, premise_3, premise_4, premise_5, premise_6, premise_8, premise_9, premise_10, premise_11, premise_12, premise_13, premise_14, premise_15, premise_16, premise_17, premise_18, premise_19, taqyid_premise_10, NecessaryAt, Necessary, PerpetualAt, Perpetual, GeneralPossibleAt, GeneralPossible, SpecialPossible, Actual, Impossible]
  repeat' apply And.intro
  all_goals decide

/-- إثبات الدعوى [إثبات الواجب] بعد تقييد [انتهاء الممكن للواجب]. -/
theorem taqyid_valid_10 {F : KripkeFrame} (M : Model F)
    (hFrame : FrameS5 F)
    (h_premise_0 : premise_0 M) -- [تصريح ذات: العالم من موجود]
    (h_premise_2 : premise_2 M) -- [حصر القسمة العقلية]
    (h_taqyid_premise_10 : taqyid_premise_10 M)
    : claim_0 M := by
  simp only [premise_0, premise_2, taqyid_premise_10, claim_0, NecessaryAt, Necessary, PerpetualAt, Perpetual, GeneralPossibleAt, GeneralPossible, SpecialPossible, Actual, Impossible] at *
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
  | { intro _w; try have _hb_0 := h_premise_0 _w; try have _hb_1 := h_premise_2 _w M.e_0; try have _hb_2 := h_premise_2 _w M.e_1; try have _hb_3 := h_premise_2 _w _e0; try have _hb_4 := h_taqyid_premise_10 _w M.e_0; try have _hb_5 := h_taqyid_premise_10 _w M.e_1; try have _hb_6 := h_taqyid_premise_10 _w _e0; try clear h_premise_0; try clear h_premise_2; try clear h_taqyid_premise_10; first | { aesop; done } | { grind } | { simp_all; first | { aesop; done } | { grind } } | { tauto } }
  | { aesop; done }
  | { tauto }

/-- قيد الحاشية (تقييد المقدمة [مخالفة الإرادتين بالإمكان]) -/
def taqyid_premise_12 {F : KripkeFrame} (M : Model F) : Prop :=
  ((NecessaryAt F F.w0 (fun (w_0 : F.World) => (∃ x_29 : F.Entity, (M.P_8 w_0 x_29)))) → (NecessaryAt F F.w0 (fun (w_1 : F.World) => (GeneralPossibleAt F w_1 (fun (w_2 : F.World) => (∃ x_30 : F.Entity, (M.P_9 w_2 x_30)))))))

def taqyid_frame_12 : KripkeFrame :=
  finiteFrame 1 2 (by decide) (by decide)
    (fun w1 w2 => (w1.val == 0 && w2.val == 0))
    (fun w1 w2 => (w1.val == 0 && w2.val == 0))
    (by decide) (by decide)

def taqyid_consistencyModel_12 : Model taqyid_frame_12 where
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
  P_13 := fun w x => ((w.val == 0 && x.val == 0) || (w.val == 0 && x.val == 1)) = true
  R_0 := fun w x y => ((w.val == 0 && x.val == 1 && y.val == 0)) = true
  R_1 := fun w x y => ((w.val == 0 && x.val == 0 && y.val == 0) || (w.val == 0 && x.val == 0 && y.val == 1) || (w.val == 0 && x.val == 1 && y.val == 0) || (w.val == 0 && x.val == 1 && y.val == 1)) = true
  R_2 := fun w x y => (false) = true

theorem taqyid_consistent_12 :
    ∃ (F : KripkeFrame) (_ : FrameS5 F) (M : Model F), premise_0 M ∧ premise_1 M ∧ premise_2 M ∧ premise_3 M ∧ premise_4 M ∧ premise_5 M ∧ premise_6 M ∧ premise_7 M ∧ premise_8 M ∧ premise_9 M ∧ premise_10 M ∧ premise_11 M ∧ premise_12 M ∧ premise_14 M ∧ premise_15 M ∧ premise_16 M ∧ premise_17 M ∧ premise_18 M ∧ premise_19 M ∧ taqyid_premise_12 M := by
  refine ⟨taqyid_frame_12, ⟨by dsimp [taqyid_frame_12, finiteFrame]; decide⟩, taqyid_consistencyModel_12, ?_⟩
  simp only [taqyid_consistencyModel_12, taqyid_frame_12, finiteFrame, premise_0, premise_1, premise_2, premise_3, premise_4, premise_5, premise_6, premise_7, premise_8, premise_9, premise_10, premise_11, premise_12, premise_14, premise_15, premise_16, premise_17, premise_18, premise_19, taqyid_premise_12, NecessaryAt, Necessary, PerpetualAt, Perpetual, GeneralPossibleAt, GeneralPossible, SpecialPossible, Actual, Impossible]
  repeat' apply And.intro
  all_goals decide

/-- إثبات الدعوى [الوحدانية] بعد تقييد [مخالفة الإرادتين بالإمكان]. -/
theorem taqyid_valid_12 {F : KripkeFrame} (M : Model F)
    (hFrame : FrameS5 F)
    (h_premise_12 : premise_12 M) -- [تعدد الواجب وتعدد الإرادة]
    (h_premise_14 : premise_14 M) -- [استحالة التمانع]
    (h_taqyid_premise_12 : taqyid_premise_12 M)
    : claim_2 M := by
  simp only [premise_12, premise_14, taqyid_premise_12, claim_2, NecessaryAt, Necessary, PerpetualAt, Perpetual, GeneralPossibleAt, GeneralPossible, SpecialPossible, Actual, Impossible] at *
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
  | { intro _w; try have _hb_0 := h_premise_12 _w; try have _hb_1 := h_premise_14 _w; try have _hb_2 := h_taqyid_premise_12 _w; try clear h_premise_12; try clear h_premise_14; try clear h_taqyid_premise_12; first | { aesop; done } | { grind } | { simp_all; first | { aesop; done } | { grind } } | { tauto } }
  | { aesop; done }
  | { tauto }

/-- قيد الحاشية (تقييد المقدمة [دلالة المعجزة على الصدق]) -/
def taqyid_premise_14 {F : KripkeFrame} (M : Model F) : Prop :=
  (NecessaryAt F F.w0 (fun (w_0 : F.World) => (∀ x_31 : F.Entity, (((M.P_10 w_0 x_31) ∧ (M.P_13 w_0 x_31)) → (M.P_11 w_0 x_31)))))

def taqyid_frame_14 : KripkeFrame :=
  finiteFrame 1 2 (by decide) (by decide)
    (fun w1 w2 => (w1.val == 0 && w2.val == 0))
    (fun w1 w2 => (w1.val == 0 && w2.val == 0))
    (by decide) (by decide)

def taqyid_consistencyModel_14 : Model taqyid_frame_14 where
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
  P_13 := fun w x => ((w.val == 0 && x.val == 0) || (w.val == 0 && x.val == 1)) = true
  R_0 := fun w x y => ((w.val == 0 && x.val == 1 && y.val == 0)) = true
  R_1 := fun w x y => ((w.val == 0 && x.val == 0 && y.val == 0) || (w.val == 0 && x.val == 0 && y.val == 1) || (w.val == 0 && x.val == 1 && y.val == 0) || (w.val == 0 && x.val == 1 && y.val == 1)) = true
  R_2 := fun w x y => (false) = true

theorem taqyid_consistent_14 :
    ∃ (F : KripkeFrame) (_ : FrameS5 F) (M : Model F), premise_0 M ∧ premise_1 M ∧ premise_2 M ∧ premise_3 M ∧ premise_4 M ∧ premise_5 M ∧ premise_6 M ∧ premise_7 M ∧ premise_8 M ∧ premise_9 M ∧ premise_10 M ∧ premise_11 M ∧ premise_12 M ∧ premise_13 M ∧ premise_14 M ∧ premise_15 M ∧ premise_17 M ∧ premise_18 M ∧ premise_19 M ∧ taqyid_premise_14 M := by
  refine ⟨taqyid_frame_14, ⟨by dsimp [taqyid_frame_14, finiteFrame]; decide⟩, taqyid_consistencyModel_14, ?_⟩
  simp only [taqyid_consistencyModel_14, taqyid_frame_14, finiteFrame, premise_0, premise_1, premise_2, premise_3, premise_4, premise_5, premise_6, premise_7, premise_8, premise_9, premise_10, premise_11, premise_12, premise_13, premise_14, premise_15, premise_17, premise_18, premise_19, taqyid_premise_14, NecessaryAt, Necessary, PerpetualAt, Perpetual, GeneralPossibleAt, GeneralPossible, SpecialPossible, Actual, Impossible]
  repeat' apply And.intro
  all_goals decide

/-- إثبات الدعوى [صدق الرسول] بعد تقييد [دلالة المعجزة على الصدق]. -/
theorem taqyid_valid_14 {F : KripkeFrame} (M : Model F)
    (hFrame : FrameS5 F)
    (h_premise_19 : premise_19 M) -- [اقتران المعجزة بالتحدي]
    (h_taqyid_premise_14 : taqyid_premise_14 M)
    : claim_3 M := by
  simp only [premise_19, taqyid_premise_14, claim_3, NecessaryAt, Necessary, PerpetualAt, Perpetual, GeneralPossibleAt, GeneralPossible, SpecialPossible, Actual, Impossible] at *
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
  | { intro _w; try have _hb_0 := h_premise_19 _w; try have _hb_1 := h_taqyid_premise_14 _w M.e_0; try have _hb_2 := h_taqyid_premise_14 _w M.e_1; try have _hb_3 := h_taqyid_premise_14 _w _e0; try clear h_premise_19; try clear h_taqyid_premise_14; first | { aesop; done } | { grind } | { simp_all; first | { aesop; done } | { grind } } | { tauto } }
  | { aesop; done }
  | { tauto }

end Razi.Texts.SanusiUmmAlBarahin.Hashiya

-- Epistemic Axiom Audit (#print axioms)
#print axioms Razi.Texts.SanusiUmmAlBarahin.Hashiya.premises_consistent
#print axioms Razi.Texts.SanusiUmmAlBarahin.Hashiya.claim_0_valid
#print axioms Razi.Texts.SanusiUmmAlBarahin.Hashiya.claim_1_valid
#print axioms Razi.Texts.SanusiUmmAlBarahin.Hashiya.claim_2_valid
#print axioms Razi.Texts.SanusiUmmAlBarahin.Hashiya.claim_3_valid
#print axioms Razi.Texts.SanusiUmmAlBarahin.Hashiya.claim_4_valid
#print axioms Razi.Texts.SanusiUmmAlBarahin.Hashiya.claim_5_valid
#print axioms Razi.Texts.SanusiUmmAlBarahin.Hashiya.man_sanad_9
#print axioms Razi.Texts.SanusiUmmAlBarahin.Hashiya.man_sanad_11
#print axioms Razi.Texts.SanusiUmmAlBarahin.Hashiya.man_sanad_13
#print axioms Razi.Texts.SanusiUmmAlBarahin.Hashiya.taqyid_consistent_10
#print axioms Razi.Texts.SanusiUmmAlBarahin.Hashiya.taqyid_valid_10
#print axioms Razi.Texts.SanusiUmmAlBarahin.Hashiya.taqyid_consistent_12
#print axioms Razi.Texts.SanusiUmmAlBarahin.Hashiya.taqyid_valid_12
#print axioms Razi.Texts.SanusiUmmAlBarahin.Hashiya.taqyid_consistent_14
#print axioms Razi.Texts.SanusiUmmAlBarahin.Hashiya.taqyid_valid_14

end
