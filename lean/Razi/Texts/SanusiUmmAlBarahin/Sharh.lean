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
# `Razi.Texts.SanusiUmmAlBarahin.Sharh`

- **الكتاب:** شرح أم البراهين ( شرح العقيدة الصغرى )
- **المصنّف:** الإمام أبو عبد الله محمد بن يوسف السنوسي التلمساني ( ت ٨٩٥ هـ )
- **المتن:** أم البراهين ( النص الحرفي الأصلي )
- **الشرح:** شرح أم البراهين ( النص الحرفي لبرهان صفات المعاني )
- **الإطار الموجه:** `S5` (إطار S5 (الضرورة العقلية السينوية-الرازية))

**Epistemic Notice:** Formal validity verified relative to explicit premise hypotheses and modal frame assumptions below. Zero `sorry`, zero custom global `axiom`s.
-/

namespace Razi.Texts.SanusiUmmAlBarahin.Sharh

structure Model (F : KripkeFrame) where
  /-- ذات: العالم -/
  e_0 : F.Entity
  /-- ذات: الحركة والسكون -/
  e_1 : F.Entity
  /-- ذات: الرسول -/
  e_2 : F.Entity
  /-- مفهوم: موجود -/
  P_0 : Concept F
  /-- مفهوم: عرض -/
  P_1 : Concept F
  /-- مفهوم: واجب الوجود -/
  P_2 : Concept F
  /-- مفهوم: ممكن الوجود -/
  P_3 : Concept F
  /-- مفهوم: مستحيل الوجود -/
  P_4 : Concept F
  /-- مفهوم: متغير من عدم إلى وجود -/
  P_5 : Concept F
  /-- مفهوم: حادث -/
  P_6 : Concept F
  /-- مفهوم: محدث -/
  P_7 : Concept F
  /-- مفهوم: قديم -/
  P_8 : Concept F
  /-- مفهوم: مماثل للحوادث -/
  P_9 : Concept F
  /-- مفهوم: محتاج إلى محل -/
  P_10 : Concept F
  /-- مفهوم: صفة -/
  P_11 : Concept F
  /-- مفهوم: متصف بصفات المعاني -/
  P_12 : Concept F
  /-- مفهوم: موجود بالفعل -/
  P_13 : Concept F
  /-- مفهوم: تمانع الإرادتين -/
  P_14 : Concept F
  /-- مفهوم: مؤيد بالمعجزة -/
  P_15 : Concept F
  /-- مفهوم: مصدق بخبر الواجب -/
  P_16 : Concept F
  /-- مفهوم: صادق في التبليغ -/
  P_17 : Concept F
  /-- مفهوم: قادر على كل ممكن -/
  P_18 : Concept F
  /-- مفهوم: عالم مريد حي -/
  P_19 : Concept F
  /-- علاقة: ملازم لـ -/
  R_0 : Relation F
  /-- علاقة: مفتقر إلى -/
  R_1 : Relation F

/-- مقدمة: [تصريح ذات: العالم من موجود] (matn.mntq) -/
def premise_0 {F : KripkeFrame} (M : Model F) : Prop :=
  (NecessaryAt F F.w0 (fun (w_0 : F.World) => (M.P_0 w_0 M.e_0)))

/-- مقدمة: [تصريح ذات: الحركة والسكون من عرض] (matn.mntq) -/
def premise_1 {F : KripkeFrame} (M : Model F) : Prop :=
  (NecessaryAt F F.w0 (fun (w_0 : F.World) => (M.P_1 w_0 M.e_1)))

/-- مقدمة: [تصريح ذات: الرسول من موجود] (matn.mntq) -/
def premise_2 {F : KripkeFrame} (M : Model F) : Prop :=
  (NecessaryAt F F.w0 (fun (w_0 : F.World) => (M.P_0 w_0 M.e_2)))

/-- تقسيم: [حصر القسمة العقلية] (matn.mntq) -/
def premise_3 {F : KripkeFrame} (M : Model F) : Prop :=
  (NecessaryAt F F.w0 (fun (w_0 : F.World) => (∀ x_0 : F.Entity, ((M.P_0 w_0 x_0) → (((M.P_2 w_0 x_0) ∨ (M.P_3 w_0 x_0)) ∧ (¬ ((M.P_2 w_0 x_0) ∧ (M.P_3 w_0 x_0))))))))

/-- مقدمة: [انتفاء المستحيل] (matn.mntq) -/
def premise_4 {F : KripkeFrame} (M : Model F) : Prop :=
  (NecessaryAt F F.w0 (fun (w_0 : F.World) => (¬ (∃ x_1 : F.Entity, (M.P_4 w_0 x_1)))))

/-- مقدمة: [تغير الأعراض المشاهد] (matn.mntq) -/
def premise_5 {F : KripkeFrame} (M : Model F) : Prop :=
  (NecessaryAt F F.w0 (fun (w_0 : F.World) => (M.P_5 w_0 M.e_1)))

/-- مقدمة: [المتغير حادث] (matn.mntq) -/
def premise_6 {F : KripkeFrame} (M : Model F) : Prop :=
  (NecessaryAt F F.w0 (fun (w_0 : F.World) => (∀ x_2 : F.Entity, ((M.P_5 w_0 x_2) → (M.P_6 w_0 x_2)))))

/-- مقدمة: [ملازمة العالم للأعراض] (matn.mntq) -/
def premise_7 {F : KripkeFrame} (M : Model F) : Prop :=
  (NecessaryAt F F.w0 (fun (w_0 : F.World) => (M.R_0 w_0 M.e_0 M.e_1)))

/-- مقدمة: [ملازم الحادث حادث] (matn.mntq) -/
def premise_8 {F : KripkeFrame} (M : Model F) : Prop :=
  (NecessaryAt F F.w0 (fun (w_0 : F.World) => (∀ x_3 : F.Entity, ((∃ x_4 : F.Entity, ((M.P_6 w_0 x_4) ∧ (M.R_0 w_0 x_3 x_4))) → (M.P_6 w_0 x_3)))))

/-- مقدمة: [افتقار الحادث إلى محدث] (matn.mntq) -/
def premise_9 {F : KripkeFrame} (M : Model F) : Prop :=
  (NecessaryAt F F.w0 (fun (w_0 : F.World) => (∀ x_5 : F.Entity, ((M.P_6 w_0 x_5) → (∃ x_6 : F.Entity, ((M.P_7 w_0 x_6) ∧ ((M.R_1 w_0 x_5 x_6) ∧ (¬ (x_6 = x_5)))))))))

/-- قاعدة علاقة: [لا انعكاس الافتقار] (matn.mntq) -/
def premise_10 {F : KripkeFrame} (M : Model F) : Prop :=
  (NecessaryAt F F.w0 (fun (w_0 : F.World) => (∀ x_7 : F.Entity, (¬ (M.R_1 w_0 x_7 x_7)))))

/-- تقسيم: [قسمة القديم والحادث] (matn.mntq) -/
def premise_11 {F : KripkeFrame} (M : Model F) : Prop :=
  (NecessaryAt F F.w0 (fun (w_0 : F.World) => (∀ x_11 : F.Entity, ((M.P_7 w_0 x_11) → (((M.P_8 w_0 x_11) ∨ (M.P_6 w_0 x_11)) ∧ (¬ ((M.P_8 w_0 x_11) ∧ (M.P_6 w_0 x_11))))))))

/-- مقدمة: [امتناع الدور والتسلسل] (matn.mntq) -/
def premise_12 {F : KripkeFrame} (M : Model F) : Prop :=
  (NecessaryAt F F.w0 (fun (w_0 : F.World) => (∀ x_12 : F.Entity, ((M.P_7 w_0 x_12) → (¬ (M.P_6 w_0 x_12))))))

/-- مقدمة: [القديم المحدث واجب الوجود] (matn.mntq) -/
def premise_13 {F : KripkeFrame} (M : Model F) : Prop :=
  (NecessaryAt F F.w0 (fun (w_0 : F.World) => (∀ x_13 : F.Entity, (((M.P_7 w_0 x_13) ∧ (M.P_8 w_0 x_13)) → (M.P_2 w_0 x_13)))))

/-- مقدمة: [مماثلة الحادث توجب الحدوث] (matn.mntq) -/
def premise_14 {F : KripkeFrame} (M : Model F) : Prop :=
  (NecessaryAt F F.w0 (fun (w_0 : F.World) => (∀ x_15 : F.Entity, ((M.P_9 w_0 x_15) → (M.P_6 w_0 x_15)))))

/-- مقدمة: [تباين الواجب والحادث] (matn.mntq) -/
def premise_15 {F : KripkeFrame} (M : Model F) : Prop :=
  (NecessaryAt F F.w0 (fun (w_0 : F.World) => (∀ x_16 : F.Entity, ((M.P_2 w_0 x_16) → (¬ (M.P_6 w_0 x_16))))))

/-- مقدمة: [المحتاج إلى محل صفة] (matn.mntq) -/
def premise_16 {F : KripkeFrame} (M : Model F) : Prop :=
  (NecessaryAt F F.w0 (fun (w_0 : F.World) => (∀ x_18 : F.Entity, ((M.P_10 w_0 x_18) → (M.P_11 w_0 x_18)))))

/-- مقدمة: [الصفة لا تتصف بصفات المعاني] (matn.mntq) -/
def premise_17 {F : KripkeFrame} (M : Model F) : Prop :=
  (NecessaryAt F F.w0 (fun (w_0 : F.World) => (∀ x_19 : F.Entity, ((M.P_11 w_0 x_19) → (¬ (M.P_12 w_0 x_19))))))

/-- مقدمة: [اتصاف الواجب بصفات المعاني] (matn.mntq) -/
def premise_18 {F : KripkeFrame} (M : Model F) : Prop :=
  (NecessaryAt F F.w0 (fun (w_0 : F.World) => (∀ x_20 : F.Entity, ((M.P_2 w_0 x_20) → (M.P_12 w_0 x_20)))))

/-- مقدمة: [وجود العالم المشاهد] (matn.mntq) -/
def premise_19 {F : KripkeFrame} (M : Model F) : Prop :=
  (NecessaryAt F F.w0 (fun (w_0 : F.World) => (M.P_13 w_0 M.e_0)))

/-- مقدمة: [تعدد الواجب يقتضي إمكان التمانع] (matn.mntq) -/
def premise_20 {F : KripkeFrame} (M : Model F) : Prop :=
  ((¬ (NecessaryAt F F.w0 (fun (w_0 : F.World) => (∀ x_22 : F.Entity, (∀ x_23 : F.Entity, (((M.P_2 w_0 x_22) ∧ (M.P_2 w_0 x_23)) → (x_22 = x_23))))))) → (NecessaryAt F F.w0 (fun (w_1 : F.World) => (GeneralPossibleAt F w_1 (fun (w_2 : F.World) => (∃ x_24 : F.Entity, (M.P_14 w_2 x_24)))))))

/-- مقدمة: [التمانع يوجب العجز وعدم العالم] (matn.mntq) -/
def premise_21 {F : KripkeFrame} (M : Model F) : Prop :=
  ((GeneralPossibleAt F F.w0 (fun (w_0 : F.World) => (∃ x_25 : F.Entity, (M.P_14 w_0 x_25)))) → (NecessaryAt F F.w0 (fun (w_1 : F.World) => (NecessaryAt F w_1 (fun (w_2 : F.World) => (¬ (∃ x_26 : F.Entity, (M.P_13 w_2 x_26))))))))

/-- مقدمة: [تأييد الرسول بالمعجزة] (matn.mntq) -/
def premise_22 {F : KripkeFrame} (M : Model F) : Prop :=
  (NecessaryAt F F.w0 (fun (w_0 : F.World) => (M.P_15 w_0 M.e_2)))

/-- مقدمة: [المعجزة تصديق إلهي] (matn.mntq) -/
def premise_23 {F : KripkeFrame} (M : Model F) : Prop :=
  (NecessaryAt F F.w0 (fun (w_0 : F.World) => (∀ x_29 : F.Entity, ((M.P_15 w_0 x_29) → (M.P_16 w_0 x_29)))))

/-- مقدمة: [استحالة الكذب في خبره تعالى] (matn.mntq) -/
def premise_24 {F : KripkeFrame} (M : Model F) : Prop :=
  (NecessaryAt F F.w0 (fun (w_0 : F.World) => (∀ x_30 : F.Entity, ((M.P_16 w_0 x_30) → (M.P_17 w_0 x_30)))))

/-- مقدمة: [المحدث متصف بالقدرة الشاملة] (sharh.mntq) -/
def premise_25 {F : KripkeFrame} (M : Model F) : Prop :=
  (NecessaryAt F F.w0 (fun (w_0 : F.World) => (∀ x_31 : F.Entity, ((M.P_2 w_0 x_31) → (M.P_18 w_0 x_31)))))

/-- مقدمة: [إيجاد الحوادث يستلزم العلم والإرادة] (sharh.mntq) -/
def premise_26 {F : KripkeFrame} (M : Model F) : Prop :=
  (NecessaryAt F F.w0 (fun (w_0 : F.World) => (∀ x_32 : F.Entity, ((M.P_18 w_0 x_32) → (M.P_19 w_0 x_32)))))

/-- دعوى: [حدوث العالم] (matn.mntq) -/
def claim_0 {F : KripkeFrame} (M : Model F) : Prop :=
  (NecessaryAt F F.w0 (fun (w_0 : F.World) => (M.P_6 w_0 M.e_0)))

/-- دعوى: [إثبات المحدث] (matn.mntq) -/
def claim_1 {F : KripkeFrame} (M : Model F) : Prop :=
  (NecessaryAt F F.w0 (fun (w_0 : F.World) => (∃ x_10 : F.Entity, (M.P_7 w_0 x_10))))

/-- دعوى: [قدم المحدث ووجوبه] (matn.mntq) -/
def claim_2 {F : KripkeFrame} (M : Model F) : Prop :=
  (NecessaryAt F F.w0 (fun (w_0 : F.World) => (∃ x_14 : F.Entity, (M.P_2 w_0 x_14))))

/-- دعوى: [مخالفة الواجب للحوادث] (matn.mntq) -/
def claim_3 {F : KripkeFrame} (M : Model F) : Prop :=
  (NecessaryAt F F.w0 (fun (w_0 : F.World) => (∀ x_17 : F.Entity, ((M.P_2 w_0 x_17) → (¬ (M.P_9 w_0 x_17))))))

/-- دعوى: [قيام الواجب بنفسه] (matn.mntq) -/
def claim_4 {F : KripkeFrame} (M : Model F) : Prop :=
  (NecessaryAt F F.w0 (fun (w_0 : F.World) => (∀ x_21 : F.Entity, ((M.P_2 w_0 x_21) → (¬ (M.P_10 w_0 x_21))))))

/-- دعوى: [الوحدانية] (matn.mntq) -/
def claim_5 {F : KripkeFrame} (M : Model F) : Prop :=
  (NecessaryAt F F.w0 (fun (w_0 : F.World) => (∀ x_27 : F.Entity, (∀ x_28 : F.Entity, (((M.P_2 w_0 x_27) ∧ (M.P_2 w_0 x_28)) → (x_27 = x_28))))))

/-- دعوى: [صدق الرسول] (matn.mntq) -/
def claim_6 {F : KripkeFrame} (M : Model F) : Prop :=
  (NecessaryAt F F.w0 (fun (w_0 : F.World) => (M.P_17 w_0 M.e_2)))

/-- دعوى: [اتصاف الواجب بالعلم والإرادة والحياة] (sharh.mntq) -/
def claim_7 {F : KripkeFrame} (M : Model F) : Prop :=
  (NecessaryAt F F.w0 (fun (w_0 : F.World) => (∀ x_33 : F.Entity, ((M.P_2 w_0 x_33) → (M.P_19 w_0 x_33)))))

def consistencyFrame : KripkeFrame :=
  finiteFrame 1 2 (by decide) (by decide)
    (fun w1 w2 => (w1.val == 0 && w2.val == 0))
    (fun w1 w2 => (w1.val == 0 && w2.val == 0))
    (by decide) (by decide)

def consistencyModel : Model consistencyFrame where
  e_0 := ⟨1, by decide⟩
  e_1 := ⟨1, by decide⟩
  e_2 := ⟨1, by decide⟩
  P_0 := fun w x => ((w.val == 0 && x.val == 1)) = true
  P_1 := fun w x => ((w.val == 0 && x.val == 0) || (w.val == 0 && x.val == 1)) = true
  P_2 := fun w x => ((w.val == 0 && x.val == 0)) = true
  P_3 := fun w x => ((w.val == 0 && x.val == 0) || (w.val == 0 && x.val == 1)) = true
  P_4 := fun w x => (false) = true
  P_5 := fun w x => ((w.val == 0 && x.val == 1)) = true
  P_6 := fun w x => ((w.val == 0 && x.val == 1)) = true
  P_7 := fun w x => ((w.val == 0 && x.val == 0)) = true
  P_8 := fun w x => ((w.val == 0 && x.val == 0) || (w.val == 0 && x.val == 1)) = true
  P_9 := fun w x => (false) = true
  P_10 := fun w x => (false) = true
  P_11 := fun w x => (false) = true
  P_12 := fun w x => ((w.val == 0 && x.val == 0) || (w.val == 0 && x.val == 1)) = true
  P_13 := fun w x => ((w.val == 0 && x.val == 0) || (w.val == 0 && x.val == 1)) = true
  P_14 := fun w x => (false) = true
  P_15 := fun w x => ((w.val == 0 && x.val == 0) || (w.val == 0 && x.val == 1)) = true
  P_16 := fun w x => ((w.val == 0 && x.val == 0) || (w.val == 0 && x.val == 1)) = true
  P_17 := fun w x => ((w.val == 0 && x.val == 0) || (w.val == 0 && x.val == 1)) = true
  P_18 := fun w x => ((w.val == 0 && x.val == 0) || (w.val == 0 && x.val == 1)) = true
  P_19 := fun w x => ((w.val == 0 && x.val == 0) || (w.val == 0 && x.val == 1)) = true
  R_0 := fun w x y => ((w.val == 0 && x.val == 1 && y.val == 1)) = true
  R_1 := fun w x y => ((w.val == 0 && x.val == 1 && y.val == 0)) = true

/-- بوابة الاتساق الإلزامية (فحص الاتساق): المقدمات متسقة ولها نموذج كريبكي منتهٍ متحقق في الإطار المحدد. -/
theorem premises_consistent :
    ∃ (F : KripkeFrame) (_ : FrameS5 F) (M : Model F), premise_0 M ∧ premise_1 M ∧ premise_2 M ∧ premise_3 M ∧ premise_4 M ∧ premise_5 M ∧ premise_6 M ∧ premise_7 M ∧ premise_8 M ∧ premise_9 M ∧ premise_10 M ∧ premise_11 M ∧ premise_12 M ∧ premise_13 M ∧ premise_14 M ∧ premise_15 M ∧ premise_16 M ∧ premise_17 M ∧ premise_18 M ∧ premise_19 M ∧ premise_20 M ∧ premise_21 M ∧ premise_22 M ∧ premise_23 M ∧ premise_24 M ∧ premise_25 M ∧ premise_26 M := by
  refine ⟨consistencyFrame, ⟨by dsimp [consistencyFrame, finiteFrame]; decide⟩, consistencyModel, ?_⟩
  simp only [consistencyModel, consistencyFrame, finiteFrame, premise_0, premise_1, premise_2, premise_3, premise_4, premise_5, premise_6, premise_7, premise_8, premise_9, premise_10, premise_11, premise_12, premise_13, premise_14, premise_15, premise_16, premise_17, premise_18, premise_19, premise_20, premise_21, premise_22, premise_23, premise_24, premise_25, premise_26, NecessaryAt, Necessary, PerpetualAt, Perpetual, GeneralPossibleAt, GeneralPossible, SpecialPossible, Actual, Impossible]
  repeat' apply And.intro
  all_goals decide

/-- إثبات اللزوم الصوري للدعوى [حدوث العالم] بناءً على الإطار `S5` والمقدمات الصريحة المستعملة فقط. -/
theorem claim_0_valid {F : KripkeFrame} (M : Model F)
    (hFrame : FrameS5 F)
    (h_premise_5 : premise_5 M) -- [تغير الأعراض المشاهد]
    (h_premise_6 : premise_6 M) -- [المتغير حادث]
    (h_premise_7 : premise_7 M) -- [ملازمة العالم للأعراض]
    (h_premise_8 : premise_8 M) -- [ملازم الحادث حادث]
    : claim_0 M := by
  simp only [premise_5, premise_6, premise_7, premise_8, claim_0, NecessaryAt, Necessary, PerpetualAt, Perpetual, GeneralPossibleAt, GeneralPossible, SpecialPossible, Actual, Impossible] at *
  classical
  have _w0 : F.World := F.w0
  obtain ⟨_e0⟩ := F.nonempty_entity
  have _hTempRefl := F.temp_refl
  have _hTempTrans := F.temp_trans
  have _hAccUniv := hFrame.acc_univ
  simp only [_hAccUniv, true_imp_iff, true_and] at *
  let _ent_0 : F.Entity := M.e_0
  let _ent_1 : F.Entity := M.e_1
  let _ent_2 : F.Entity := M.e_2
  first
  | { grind }
  | { apply Classical.byContradiction; intro _h_neg; simp only [Classical.not_forall, not_exists, Classical.not_imp, Classical.not_not] at *; first | { grind } | { aesop; done } }
  | { repeat intro; razi_saturate; first | { razi_close_exists } | { grind } | { aesop; done } | { tauto } }
  | { intro _w; try have _hb_0 := h_premise_5 _w; try have _hb_1 := h_premise_6 _w M.e_0; try have _hb_2 := h_premise_6 _w M.e_1; try have _hb_3 := h_premise_6 _w M.e_2; try have _hb_4 := h_premise_6 _w _e0; try have _hb_5 := h_premise_7 _w; try have _hb_6 := h_premise_8 _w M.e_0; try have _hb_7 := h_premise_8 _w M.e_1; try have _hb_8 := h_premise_8 _w M.e_2; try have _hb_9 := h_premise_8 _w _e0; try clear h_premise_5; try clear h_premise_6; try clear h_premise_7; try clear h_premise_8; first | { aesop; done } | { grind } | { simp_all; first | { aesop; done } | { grind } } | { tauto } }
  | { aesop; done }
  | { tauto }

/-- إثبات اللزوم الصوري للدعوى [إثبات المحدث] بناءً على الإطار `S5` والمقدمات الصريحة المستعملة فقط. -/
theorem claim_1_valid {F : KripkeFrame} (M : Model F)
    (hFrame : FrameS5 F)
    (h_premise_5 : premise_5 M) -- [تغير الأعراض المشاهد]
    (h_premise_6 : premise_6 M) -- [المتغير حادث]
    (h_premise_9 : premise_9 M) -- [افتقار الحادث إلى محدث]
    : claim_1 M := by
  simp only [premise_5, premise_6, premise_9, claim_1, NecessaryAt, Necessary, PerpetualAt, Perpetual, GeneralPossibleAt, GeneralPossible, SpecialPossible, Actual, Impossible] at *
  classical
  have _w0 : F.World := F.w0
  obtain ⟨_e0⟩ := F.nonempty_entity
  have _hTempRefl := F.temp_refl
  have _hTempTrans := F.temp_trans
  have _hAccUniv := hFrame.acc_univ
  simp only [_hAccUniv, true_imp_iff, true_and] at *
  let _ent_0 : F.Entity := M.e_0
  let _ent_1 : F.Entity := M.e_1
  let _ent_2 : F.Entity := M.e_2
  first
  | { grind }
  | { apply Classical.byContradiction; intro _h_neg; simp only [Classical.not_forall, not_exists, Classical.not_imp, Classical.not_not] at *; first | { grind } | { aesop; done } }
  | { repeat intro; razi_saturate; first | { razi_close_exists } | { grind } | { aesop; done } | { tauto } }
  | { intro _w; try have _hb_0 := h_premise_5 _w; try have _hb_1 := h_premise_6 _w M.e_0; try have _hb_2 := h_premise_6 _w M.e_1; try have _hb_3 := h_premise_6 _w M.e_2; try have _hb_4 := h_premise_6 _w _e0; try have _hb_5 := h_premise_9 _w M.e_0; try have _hb_6 := h_premise_9 _w M.e_1; try have _hb_7 := h_premise_9 _w M.e_2; try have _hb_8 := h_premise_9 _w _e0; try clear h_premise_5; try clear h_premise_6; try clear h_premise_9; first | { aesop; done } | { grind } | { simp_all; first | { aesop; done } | { grind } } | { tauto } }
  | { aesop; done }
  | { tauto }

/-- إثبات اللزوم الصوري للدعوى [قدم المحدث ووجوبه] بناءً على الإطار `S5` والمقدمات الصريحة المستعملة فقط. -/
theorem claim_2_valid {F : KripkeFrame} (M : Model F)
    (hFrame : FrameS5 F)
    (h_premise_5 : premise_5 M) -- [تغير الأعراض المشاهد]
    (h_premise_6 : premise_6 M) -- [المتغير حادث]
    (h_premise_9 : premise_9 M) -- [افتقار الحادث إلى محدث]
    (h_premise_11 : premise_11 M) -- [قسمة القديم والحادث]
    (h_premise_12 : premise_12 M) -- [امتناع الدور والتسلسل]
    (h_premise_13 : premise_13 M) -- [القديم المحدث واجب الوجود]
    : claim_2 M := by
  simp only [premise_5, premise_6, premise_9, premise_11, premise_12, premise_13, claim_2, NecessaryAt, Necessary, PerpetualAt, Perpetual, GeneralPossibleAt, GeneralPossible, SpecialPossible, Actual, Impossible] at *
  classical
  have _w0 : F.World := F.w0
  obtain ⟨_e0⟩ := F.nonempty_entity
  have _hTempRefl := F.temp_refl
  have _hTempTrans := F.temp_trans
  have _hAccUniv := hFrame.acc_univ
  simp only [_hAccUniv, true_imp_iff, true_and] at *
  let _ent_0 : F.Entity := M.e_0
  let _ent_1 : F.Entity := M.e_1
  let _ent_2 : F.Entity := M.e_2
  first
  | { grind }
  | { apply Classical.byContradiction; intro _h_neg; simp only [Classical.not_forall, not_exists, Classical.not_imp, Classical.not_not] at *; first | { grind } | { aesop; done } }
  | { repeat intro; razi_saturate; first | { razi_close_exists } | { grind } | { aesop; done } | { tauto } }
  | { intro _w; try have _hb_0 := h_premise_5 _w; try have _hb_1 := h_premise_6 _w M.e_0; try have _hb_2 := h_premise_6 _w M.e_1; try have _hb_3 := h_premise_6 _w M.e_2; try have _hb_4 := h_premise_6 _w _e0; try have _hb_5 := h_premise_9 _w M.e_0; try have _hb_6 := h_premise_9 _w M.e_1; try have _hb_7 := h_premise_9 _w M.e_2; try have _hb_8 := h_premise_9 _w _e0; try have _hb_9 := h_premise_11 _w M.e_0; try have _hb_10 := h_premise_11 _w M.e_1; try have _hb_11 := h_premise_11 _w M.e_2; try have _hb_12 := h_premise_11 _w _e0; try have _hb_13 := h_premise_12 _w M.e_0; try have _hb_14 := h_premise_12 _w M.e_1; try have _hb_15 := h_premise_12 _w M.e_2; try have _hb_16 := h_premise_12 _w _e0; try have _hb_17 := h_premise_13 _w M.e_0; try have _hb_18 := h_premise_13 _w M.e_1; try have _hb_19 := h_premise_13 _w M.e_2; try have _hb_20 := h_premise_13 _w _e0; try clear h_premise_5; try clear h_premise_6; try clear h_premise_9; try clear h_premise_11; try clear h_premise_12; try clear h_premise_13; first | { aesop; done } | { grind } | { simp_all; first | { aesop; done } | { grind } } | { tauto } }
  | { aesop; done }
  | { tauto }

/-- إثبات اللزوم الصوري للدعوى [مخالفة الواجب للحوادث] بناءً على الإطار `S5` والمقدمات الصريحة المستعملة فقط. -/
theorem claim_3_valid {F : KripkeFrame} (M : Model F)
    (hFrame : FrameS5 F)
    (h_premise_14 : premise_14 M) -- [مماثلة الحادث توجب الحدوث]
    (h_premise_15 : premise_15 M) -- [تباين الواجب والحادث]
    : claim_3 M := by
  simp only [premise_14, premise_15, claim_3, NecessaryAt, Necessary, PerpetualAt, Perpetual, GeneralPossibleAt, GeneralPossible, SpecialPossible, Actual, Impossible] at *
  classical
  have _w0 : F.World := F.w0
  obtain ⟨_e0⟩ := F.nonempty_entity
  have _hTempRefl := F.temp_refl
  have _hTempTrans := F.temp_trans
  have _hAccUniv := hFrame.acc_univ
  simp only [_hAccUniv, true_imp_iff, true_and] at *
  let _ent_0 : F.Entity := M.e_0
  let _ent_1 : F.Entity := M.e_1
  let _ent_2 : F.Entity := M.e_2
  first
  | { grind }
  | { apply Classical.byContradiction; intro _h_neg; simp only [Classical.not_forall, not_exists, Classical.not_imp, Classical.not_not] at *; first | { grind } | { aesop; done } }
  | { repeat intro; razi_saturate; first | { razi_close_exists } | { grind } | { aesop; done } | { tauto } }
  | { intro _w; try have _hb_0 := h_premise_14 _w M.e_0; try have _hb_1 := h_premise_14 _w M.e_1; try have _hb_2 := h_premise_14 _w M.e_2; try have _hb_3 := h_premise_14 _w _e0; try have _hb_4 := h_premise_15 _w M.e_0; try have _hb_5 := h_premise_15 _w M.e_1; try have _hb_6 := h_premise_15 _w M.e_2; try have _hb_7 := h_premise_15 _w _e0; try clear h_premise_14; try clear h_premise_15; first | { aesop; done } | { grind } | { simp_all; first | { aesop; done } | { grind } } | { tauto } }
  | { aesop; done }
  | { tauto }

/-- إثبات اللزوم الصوري للدعوى [قيام الواجب بنفسه] بناءً على الإطار `S5` والمقدمات الصريحة المستعملة فقط. -/
theorem claim_4_valid {F : KripkeFrame} (M : Model F)
    (hFrame : FrameS5 F)
    (h_premise_16 : premise_16 M) -- [المحتاج إلى محل صفة]
    (h_premise_17 : premise_17 M) -- [الصفة لا تتصف بصفات المعاني]
    (h_premise_18 : premise_18 M) -- [اتصاف الواجب بصفات المعاني]
    : claim_4 M := by
  simp only [premise_16, premise_17, premise_18, claim_4, NecessaryAt, Necessary, PerpetualAt, Perpetual, GeneralPossibleAt, GeneralPossible, SpecialPossible, Actual, Impossible] at *
  classical
  have _w0 : F.World := F.w0
  obtain ⟨_e0⟩ := F.nonempty_entity
  have _hTempRefl := F.temp_refl
  have _hTempTrans := F.temp_trans
  have _hAccUniv := hFrame.acc_univ
  simp only [_hAccUniv, true_imp_iff, true_and] at *
  let _ent_0 : F.Entity := M.e_0
  let _ent_1 : F.Entity := M.e_1
  let _ent_2 : F.Entity := M.e_2
  first
  | { grind }
  | { apply Classical.byContradiction; intro _h_neg; simp only [Classical.not_forall, not_exists, Classical.not_imp, Classical.not_not] at *; first | { grind } | { aesop; done } }
  | { repeat intro; razi_saturate; first | { razi_close_exists } | { grind } | { aesop; done } | { tauto } }
  | { intro _w; try have _hb_0 := h_premise_16 _w M.e_0; try have _hb_1 := h_premise_16 _w M.e_1; try have _hb_2 := h_premise_16 _w M.e_2; try have _hb_3 := h_premise_16 _w _e0; try have _hb_4 := h_premise_17 _w M.e_0; try have _hb_5 := h_premise_17 _w M.e_1; try have _hb_6 := h_premise_17 _w M.e_2; try have _hb_7 := h_premise_17 _w _e0; try have _hb_8 := h_premise_18 _w M.e_0; try have _hb_9 := h_premise_18 _w M.e_1; try have _hb_10 := h_premise_18 _w M.e_2; try have _hb_11 := h_premise_18 _w _e0; try clear h_premise_16; try clear h_premise_17; try clear h_premise_18; first | { aesop; done } | { grind } | { simp_all; first | { aesop; done } | { grind } } | { tauto } }
  | { aesop; done }
  | { tauto }

/-- إثبات اللزوم الصوري للدعوى [الوحدانية] بناءً على الإطار `S5` والمقدمات الصريحة المستعملة فقط. -/
theorem claim_5_valid {F : KripkeFrame} (M : Model F)
    (hFrame : FrameS5 F)
    (h_premise_19 : premise_19 M) -- [وجود العالم المشاهد]
    (h_premise_20 : premise_20 M) -- [تعدد الواجب يقتضي إمكان التمانع]
    (h_premise_21 : premise_21 M) -- [التمانع يوجب العجز وعدم العالم]
    : claim_5 M := by
  simp only [premise_19, premise_20, premise_21, claim_5, NecessaryAt, Necessary, PerpetualAt, Perpetual, GeneralPossibleAt, GeneralPossible, SpecialPossible, Actual, Impossible] at *
  classical
  have _w0 : F.World := F.w0
  obtain ⟨_e0⟩ := F.nonempty_entity
  have _hTempRefl := F.temp_refl
  have _hTempTrans := F.temp_trans
  have _hAccUniv := hFrame.acc_univ
  simp only [_hAccUniv, true_imp_iff, true_and] at *
  let _ent_0 : F.Entity := M.e_0
  let _ent_1 : F.Entity := M.e_1
  let _ent_2 : F.Entity := M.e_2
  first
  | { grind }
  | { apply Classical.byContradiction; intro _h_neg; simp only [Classical.not_forall, not_exists, Classical.not_imp, Classical.not_not] at *; first | { grind } | { aesop; done } }
  | { repeat intro; razi_saturate; first | { razi_close_exists } | { grind } | { aesop; done } | { tauto } }
  | { intro _w; try have _hb_0 := h_premise_19 _w; try have _hb_1 := h_premise_20 _w; try have _hb_2 := h_premise_21 _w; try clear h_premise_19; try clear h_premise_20; try clear h_premise_21; first | { aesop; done } | { grind } | { simp_all; first | { aesop; done } | { grind } } | { tauto } }
  | { aesop; done }
  | { tauto }

/-- إثبات اللزوم الصوري للدعوى [صدق الرسول] بناءً على الإطار `S5` والمقدمات الصريحة المستعملة فقط. -/
theorem claim_6_valid {F : KripkeFrame} (M : Model F)
    (hFrame : FrameS5 F)
    (h_premise_22 : premise_22 M) -- [تأييد الرسول بالمعجزة]
    (h_premise_23 : premise_23 M) -- [المعجزة تصديق إلهي]
    (h_premise_24 : premise_24 M) -- [استحالة الكذب في خبره تعالى]
    : claim_6 M := by
  simp only [premise_22, premise_23, premise_24, claim_6, NecessaryAt, Necessary, PerpetualAt, Perpetual, GeneralPossibleAt, GeneralPossible, SpecialPossible, Actual, Impossible] at *
  classical
  have _w0 : F.World := F.w0
  obtain ⟨_e0⟩ := F.nonempty_entity
  have _hTempRefl := F.temp_refl
  have _hTempTrans := F.temp_trans
  have _hAccUniv := hFrame.acc_univ
  simp only [_hAccUniv, true_imp_iff, true_and] at *
  let _ent_0 : F.Entity := M.e_0
  let _ent_1 : F.Entity := M.e_1
  let _ent_2 : F.Entity := M.e_2
  first
  | { grind }
  | { apply Classical.byContradiction; intro _h_neg; simp only [Classical.not_forall, not_exists, Classical.not_imp, Classical.not_not] at *; first | { grind } | { aesop; done } }
  | { repeat intro; razi_saturate; first | { razi_close_exists } | { grind } | { aesop; done } | { tauto } }
  | { intro _w; try have _hb_0 := h_premise_22 _w; try have _hb_1 := h_premise_23 _w M.e_0; try have _hb_2 := h_premise_23 _w M.e_1; try have _hb_3 := h_premise_23 _w M.e_2; try have _hb_4 := h_premise_23 _w _e0; try have _hb_5 := h_premise_24 _w M.e_0; try have _hb_6 := h_premise_24 _w M.e_1; try have _hb_7 := h_premise_24 _w M.e_2; try have _hb_8 := h_premise_24 _w _e0; try clear h_premise_22; try clear h_premise_23; try clear h_premise_24; first | { aesop; done } | { grind } | { simp_all; first | { aesop; done } | { grind } } | { tauto } }
  | { aesop; done }
  | { tauto }

/-- إثبات اللزوم الصوري للدعوى [اتصاف الواجب بالعلم والإرادة والحياة] بناءً على الإطار `S5` والمقدمات الصريحة المستعملة فقط. -/
theorem claim_7_valid {F : KripkeFrame} (M : Model F)
    (hFrame : FrameS5 F)
    (h_premise_25 : premise_25 M) -- [المحدث متصف بالقدرة الشاملة]
    (h_premise_26 : premise_26 M) -- [إيجاد الحوادث يستلزم العلم والإرادة]
    : claim_7 M := by
  simp only [premise_25, premise_26, claim_7, NecessaryAt, Necessary, PerpetualAt, Perpetual, GeneralPossibleAt, GeneralPossible, SpecialPossible, Actual, Impossible] at *
  classical
  have _w0 : F.World := F.w0
  obtain ⟨_e0⟩ := F.nonempty_entity
  have _hTempRefl := F.temp_refl
  have _hTempTrans := F.temp_trans
  have _hAccUniv := hFrame.acc_univ
  simp only [_hAccUniv, true_imp_iff, true_and] at *
  let _ent_0 : F.Entity := M.e_0
  let _ent_1 : F.Entity := M.e_1
  let _ent_2 : F.Entity := M.e_2
  first
  | { grind }
  | { apply Classical.byContradiction; intro _h_neg; simp only [Classical.not_forall, not_exists, Classical.not_imp, Classical.not_not] at *; first | { grind } | { aesop; done } }
  | { repeat intro; razi_saturate; first | { razi_close_exists } | { grind } | { aesop; done } | { tauto } }
  | { intro _w; try have _hb_0 := h_premise_25 _w M.e_0; try have _hb_1 := h_premise_25 _w M.e_1; try have _hb_2 := h_premise_25 _w M.e_2; try have _hb_3 := h_premise_25 _w _e0; try have _hb_4 := h_premise_26 _w M.e_0; try have _hb_5 := h_premise_26 _w M.e_1; try have _hb_6 := h_premise_26 _w M.e_2; try have _hb_7 := h_premise_26 _w _e0; try clear h_premise_25; try clear h_premise_26; first | { aesop; done } | { grind } | { simp_all; first | { aesop; done } | { grind } } | { tauto } }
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
#print axioms Razi.Texts.SanusiUmmAlBarahin.Sharh.claim_6_valid
#print axioms Razi.Texts.SanusiUmmAlBarahin.Sharh.claim_7_valid

end
