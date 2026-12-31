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
# `Razi.Texts.KalamNonDeception.IstihalatAlKadhib`

- **الكتاب:** المواقف في علم الكلام وشرح المقاصد وأم البراهين : مسألة الكلام النفسي واستحالة الكذب
- **المصنّف:** عضد الدين الإيجي ( ت ٧٥٦ هـ ) وسعد الدين التفتازاني ( ت ٧٩٣ هـ ) والإمام السنوسي
- **المتن:** إشكال استحالة الكذب على أصول الأشاعرة ( بلا تحسين وتقبيح عقلي )
- **الإطار الموجه:** `S5` (إطار S5 (الضرورة العقلية السينوية-الرازية))

**Epistemic Notice:** Formal validity verified relative to explicit premise hypotheses and modal frame assumptions below. Zero `sorry`, zero custom global `axiom`s.
-/

namespace Razi.Texts.KalamNonDeception.IstihalatAlKadhib

structure Model (F : KripkeFrame) where
  /-- ذات: الواجب -/
  e_0 : F.Entity
  /-- ذات: الكلام الأزلي -/
  e_1 : F.Entity
  /-- ذات: المضمون الكوني -/
  e_2 : F.Entity
  /-- مفهوم: واجب الوجود -/
  P_0 : Concept F
  /-- مفهوم: مضمون -/
  P_1 : Concept F
  /-- مفهوم: صادق -/
  P_2 : Concept F
  /-- مفهوم: كاذب -/
  P_3 : Concept F
  /-- علاقة: يعلم -/
  R_0 : Relation F
  /-- علاقة: يخبر بـ -/
  R_1 : Relation F

/-- مقدمة: [تصريح ذات: الواجب من واجب الوجود] (istihalat_al_kadhib.mntq) -/
def premise_0 {F : KripkeFrame} (M : Model F) : Prop :=
  (NecessaryAt F F.w0 (fun (w_0 : F.World) => (M.P_0 w_0 M.e_0)))

/-- مقدمة: [تصريح ذات: المضمون الكوني من مضمون] (istihalat_al_kadhib.mntq) -/
def premise_1 {F : KripkeFrame} (M : Model F) : Prop :=
  (NecessaryAt F F.w0 (fun (w_0 : F.World) => (M.P_1 w_0 M.e_2)))

/-- مقدمة: [تغاير الواجب والمضمون] (istihalat_al_kadhib.mntq) -/
def premise_2 {F : KripkeFrame} (M : Model F) : Prop :=
  (NecessaryAt F F.w0 (fun (w_0 : F.World) => (¬ (M.e_0 = M.e_2))))

/-- مقدمة: [تغاير الكلام والمضمون] (istihalat_al_kadhib.mntq) -/
def premise_3 {F : KripkeFrame} (M : Model F) : Prop :=
  (NecessaryAt F F.w0 (fun (w_0 : F.World) => (¬ (M.e_1 = M.e_2))))

/-- تقسيم: [حصر الصدق والكذب] (istihalat_al_kadhib.mntq) -/
def premise_4 {F : KripkeFrame} (M : Model F) : Prop :=
  (NecessaryAt F F.w0 (fun (w_0 : F.World) => (∀ x_0 : F.Entity, ((M.P_1 w_0 x_0) → (((M.P_2 w_0 x_0) ∨ (M.P_3 w_0 x_0)) ∧ (¬ ((M.P_2 w_0 x_0) ∧ (M.P_3 w_0 x_0))))))))

/-- مقدمة: [الكاذب مضمون] (istihalat_al_kadhib.mntq) -/
def premise_5 {F : KripkeFrame} (M : Model F) : Prop :=
  (NecessaryAt F F.w0 (fun (w_0 : F.World) => (∀ x_1 : F.Entity, ((M.P_3 w_0 x_1) → (M.P_1 w_0 x_1)))))

/-- مقدمة: [شمول العلم] (istihalat_al_kadhib.mntq) -/
def premise_6 {F : KripkeFrame} (M : Model F) : Prop :=
  (NecessaryAt F F.w0 (fun (w_0 : F.World) => (∀ x_2 : F.Entity, ((M.P_1 w_0 x_2) → (M.R_0 w_0 M.e_0 x_2)))))

/-- مقدمة: [إمكان المضمون] (istihalat_al_kadhib.mntq) -/
def premise_7 {F : KripkeFrame} (M : Model F) : Prop :=
  ((GeneralPossibleAt F F.w0 (fun (w_0 : F.World) => (M.P_2 w_0 M.e_2))) ∧ (GeneralPossibleAt F F.w0 (fun (w_1 : F.World) => (¬ (M.P_2 w_1 M.e_2)))))

/-- مقدمة: [صدق الخبر بالفعل] (istihalat_al_kadhib.mntq) -/
def premise_8 {F : KripkeFrame} (M : Model F) : Prop :=
  (Actual (F := F) (fun (w_0 : F.World) => (M.P_2 w_0 M.e_2)))

/-- مقدمة: [عدم الكذب بالفعل] (istihalat_al_kadhib.mntq) -/
def premise_9 {F : KripkeFrame} (M : Model F) : Prop :=
  (Actual (F := F) (fun (w_0 : F.World) => (¬ (∃ x_3 : F.Entity, ((M.P_3 w_0 x_3) ∧ (M.R_1 w_0 M.e_1 x_3))))))

/-- مقدمة: [إخبار الكلام بالفعل] (istihalat_al_kadhib.mntq) -/
def premise_10 {F : KripkeFrame} (M : Model F) : Prop :=
  (Actual (F := F) (fun (w_0 : F.World) => (M.R_1 w_0 M.e_1 M.e_2)))

/-- مقدمة: [شمول الكلام للعلم] (istihalat_al_kadhib.mntq) -/
def premise_11 {F : KripkeFrame} (M : Model F) : Prop :=
  (NecessaryAt F F.w0 (fun (w_0 : F.World) => (∀ x_4 : F.Entity, (((M.P_1 w_0 x_4) ∧ (M.R_1 w_0 M.e_1 x_4)) → (M.P_2 w_0 x_4)))))

/-- دعوى: [استحالة الكذب] (istihalat_al_kadhib.mntq) -/
def claim_0 {F : KripkeFrame} (M : Model F) : Prop :=
  (NecessaryAt F F.w0 (fun (w_0 : F.World) => (¬ (∃ x_5 : F.Entity, ((M.P_3 w_0 x_5) ∧ (M.R_1 w_0 M.e_1 x_5))))))

def consistencyFrame : KripkeFrame :=
  finiteFrame 2 2 (by decide) (by decide)
    (fun w1 w2 => (w1.val == 0 && w2.val == 0) || (w1.val == 0 && w2.val == 1) || (w1.val == 1 && w2.val == 0) || (w1.val == 1 && w2.val == 1))
    (fun w1 w2 => (w1.val == 0 && w2.val == 0) || (w1.val == 0 && w2.val == 1) || (w1.val == 1 && w2.val == 0) || (w1.val == 1 && w2.val == 1))
    (by decide) (by decide)

def consistencyModel : Model consistencyFrame where
  e_0 := ⟨1, by decide⟩
  e_1 := ⟨1, by decide⟩
  e_2 := ⟨0, by decide⟩
  P_0 := fun w x => ((w.val == 0 && x.val == 0) || (w.val == 0 && x.val == 1) || (w.val == 1 && x.val == 0) || (w.val == 1 && x.val == 1)) = true
  P_1 := fun w x => ((w.val == 0 && x.val == 0) || (w.val == 0 && x.val == 1) || (w.val == 1 && x.val == 0) || (w.val == 1 && x.val == 1)) = true
  P_2 := fun w x => ((w.val == 0 && x.val == 0) || (w.val == 0 && x.val == 1)) = true
  P_3 := fun w x => ((w.val == 1 && x.val == 0) || (w.val == 1 && x.val == 1)) = true
  R_0 := fun w x y => ((w.val == 0 && x.val == 0 && y.val == 0) || (w.val == 0 && x.val == 0 && y.val == 1) || (w.val == 0 && x.val == 1 && y.val == 0) || (w.val == 0 && x.val == 1 && y.val == 1) || (w.val == 1 && x.val == 0 && y.val == 0) || (w.val == 1 && x.val == 0 && y.val == 1) || (w.val == 1 && x.val == 1 && y.val == 0) || (w.val == 1 && x.val == 1 && y.val == 1)) = true
  R_1 := fun w x y => ((w.val == 0 && x.val == 0 && y.val == 0) || (w.val == 0 && x.val == 0 && y.val == 1) || (w.val == 0 && x.val == 1 && y.val == 0) || (w.val == 0 && x.val == 1 && y.val == 1) || (w.val == 1 && x.val == 0 && y.val == 0) || (w.val == 1 && x.val == 0 && y.val == 1)) = true

/-- بوابة الاتساق الإلزامية (فحص الاتساق): المقدمات متسقة ولها نموذج كريبكي منتهٍ متحقق في الإطار المحدد. -/
theorem premises_consistent :
    ∃ (F : KripkeFrame) (_ : FrameS5 F) (M : Model F), premise_0 M ∧ premise_1 M ∧ premise_2 M ∧ premise_3 M ∧ premise_4 M ∧ premise_5 M ∧ premise_6 M ∧ premise_7 M ∧ premise_8 M ∧ premise_9 M ∧ premise_10 M ∧ premise_11 M := by
  refine ⟨consistencyFrame, ⟨by dsimp [consistencyFrame, finiteFrame]; decide⟩, consistencyModel, ?_⟩
  simp only [consistencyModel, consistencyFrame, finiteFrame, premise_0, premise_1, premise_2, premise_3, premise_4, premise_5, premise_6, premise_7, premise_8, premise_9, premise_10, premise_11, NecessaryAt, Necessary, PerpetualAt, Perpetual, GeneralPossibleAt, GeneralPossible, SpecialPossible, Actual, Impossible]
  repeat' apply And.intro
  all_goals decide

/-- إثبات اللزوم الصوري للدعوى [استحالة الكذب] بناءً على الإطار `S5` والمقدمات الصريحة المستعملة فقط. -/
theorem claim_0_valid {F : KripkeFrame} (M : Model F)
    (hFrame : FrameS5 F)
    (h_premise_4 : premise_4 M) -- [حصر الصدق والكذب]
    (h_premise_5 : premise_5 M) -- [الكاذب مضمون]
    (h_premise_11 : premise_11 M) -- [شمول الكلام للعلم]
    : claim_0 M := by
  simp only [premise_4, premise_5, premise_11, claim_0, NecessaryAt, Necessary, PerpetualAt, Perpetual, GeneralPossibleAt, GeneralPossible, SpecialPossible, Actual, Impossible] at *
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
  | { intro _w; try have _hb_0 := h_premise_4 _w M.e_0; try have _hb_1 := h_premise_4 _w M.e_1; try have _hb_2 := h_premise_4 _w M.e_2; try have _hb_3 := h_premise_4 _w _e0; try have _hb_4 := h_premise_5 _w M.e_0; try have _hb_5 := h_premise_5 _w M.e_1; try have _hb_6 := h_premise_5 _w M.e_2; try have _hb_7 := h_premise_5 _w _e0; try have _hb_8 := h_premise_11 _w M.e_0; try have _hb_9 := h_premise_11 _w M.e_1; try have _hb_10 := h_premise_11 _w M.e_2; try have _hb_11 := h_premise_11 _w _e0; try clear h_premise_4; try clear h_premise_5; try clear h_premise_11; first | { aesop; done } | { grind } | { simp_all; first | { aesop; done } | { grind } } | { tauto } }
  | { aesop; done }
  | { tauto }

def man_frame_3 : KripkeFrame :=
  finiteFrame 2 2 (by decide) (by decide)
    (fun w1 w2 => (w1.val == 0 && w2.val == 0) || (w1.val == 0 && w2.val == 1) || (w1.val == 1 && w2.val == 0) || (w1.val == 1 && w2.val == 1))
    (fun w1 w2 => (w1.val == 0 && w2.val == 0) || (w1.val == 0 && w2.val == 1) || (w1.val == 1 && w2.val == 0) || (w1.val == 1 && w2.val == 1))
    (by decide) (by decide)

def man_countermodel_3 : Model man_frame_3 where
  e_0 := ⟨1, by decide⟩
  e_1 := ⟨1, by decide⟩
  e_2 := ⟨0, by decide⟩
  P_0 := fun w x => ((w.val == 0 && x.val == 0) || (w.val == 0 && x.val == 1) || (w.val == 1 && x.val == 0) || (w.val == 1 && x.val == 1)) = true
  P_1 := fun w x => ((w.val == 0 && x.val == 0) || (w.val == 0 && x.val == 1) || (w.val == 1 && x.val == 0) || (w.val == 1 && x.val == 1)) = true
  P_2 := fun w x => ((w.val == 0 && x.val == 0) || (w.val == 0 && x.val == 1)) = true
  P_3 := fun w x => ((w.val == 1 && x.val == 0) || (w.val == 1 && x.val == 1)) = true
  R_0 := fun w x y => ((w.val == 0 && x.val == 0 && y.val == 0) || (w.val == 0 && x.val == 0 && y.val == 1) || (w.val == 0 && x.val == 1 && y.val == 0) || (w.val == 0 && x.val == 1 && y.val == 1) || (w.val == 1 && x.val == 0 && y.val == 0) || (w.val == 1 && x.val == 0 && y.val == 1) || (w.val == 1 && x.val == 1 && y.val == 0) || (w.val == 1 && x.val == 1 && y.val == 1)) = true
  R_1 := fun w x y => ((w.val == 0 && x.val == 0 && y.val == 0) || (w.val == 0 && x.val == 0 && y.val == 1) || (w.val == 0 && x.val == 1 && y.val == 0) || (w.val == 0 && x.val == 1 && y.val == 1) || (w.val == 1 && x.val == 0 && y.val == 0) || (w.val == 1 && x.val == 0 && y.val == 1) || (w.val == 1 && x.val == 1 && y.val == 0) || (w.val == 1 && x.val == 1 && y.val == 1)) = true

/-- سند المنع على المقدمة [شمول الكلام للعلم] عن الدعوى [استحالة الكذب]: نموذج كريبكي منتهٍ متحقق في نواة Lean 4. -/
theorem man_sanad_3 :
    ∃ (F : KripkeFrame) (_ : FrameS5 F) (M : Model F), (premise_0 M ∧ premise_1 M ∧ premise_2 M ∧ premise_3 M ∧ premise_4 M ∧ premise_5 M ∧ premise_6 M ∧ premise_7 M ∧ premise_8 M ∧ premise_9 M ∧ premise_10 M) ∧ ¬ claim_0 M := by
  refine ⟨man_frame_3, ⟨by dsimp [man_frame_3, finiteFrame]; decide⟩, man_countermodel_3, ?_⟩
  simp only [man_countermodel_3, man_frame_3, finiteFrame, premise_0, premise_1, premise_2, premise_3, premise_4, premise_5, premise_6, premise_7, premise_8, premise_9, premise_10, claim_0, NecessaryAt, Necessary, PerpetualAt, Perpetual, GeneralPossibleAt, GeneralPossible, SpecialPossible, Actual, Impossible]
  repeat' apply And.intro
  all_goals decide

/-- قيد الحاشية (تقييد المقدمة [شمول الكلام للعلم]) -/
def taqyid_premise_4 {F : KripkeFrame} (M : Model F) : Prop :=
  (NecessaryAt F F.w0 (fun (w_0 : F.World) => (∀ x_6 : F.Entity, (((M.P_1 w_0 x_6) ∧ (M.R_1 w_0 M.e_1 x_6)) → (M.P_2 w_0 x_6)))))

def taqyid_frame_4 : KripkeFrame :=
  finiteFrame 2 2 (by decide) (by decide)
    (fun w1 w2 => (w1.val == 0 && w2.val == 0) || (w1.val == 0 && w2.val == 1) || (w1.val == 1 && w2.val == 0) || (w1.val == 1 && w2.val == 1))
    (fun w1 w2 => (w1.val == 0 && w2.val == 0) || (w1.val == 0 && w2.val == 1) || (w1.val == 1 && w2.val == 0) || (w1.val == 1 && w2.val == 1))
    (by decide) (by decide)

def taqyid_consistencyModel_4 : Model taqyid_frame_4 where
  e_0 := ⟨1, by decide⟩
  e_1 := ⟨1, by decide⟩
  e_2 := ⟨0, by decide⟩
  P_0 := fun w x => ((w.val == 0 && x.val == 0) || (w.val == 0 && x.val == 1) || (w.val == 1 && x.val == 0) || (w.val == 1 && x.val == 1)) = true
  P_1 := fun w x => ((w.val == 0 && x.val == 0) || (w.val == 0 && x.val == 1) || (w.val == 1 && x.val == 0) || (w.val == 1 && x.val == 1)) = true
  P_2 := fun w x => ((w.val == 0 && x.val == 0) || (w.val == 0 && x.val == 1)) = true
  P_3 := fun w x => ((w.val == 1 && x.val == 0) || (w.val == 1 && x.val == 1)) = true
  R_0 := fun w x y => ((w.val == 0 && x.val == 0 && y.val == 0) || (w.val == 0 && x.val == 0 && y.val == 1) || (w.val == 0 && x.val == 1 && y.val == 0) || (w.val == 0 && x.val == 1 && y.val == 1) || (w.val == 1 && x.val == 0 && y.val == 0) || (w.val == 1 && x.val == 0 && y.val == 1) || (w.val == 1 && x.val == 1 && y.val == 0) || (w.val == 1 && x.val == 1 && y.val == 1)) = true
  R_1 := fun w x y => ((w.val == 0 && x.val == 0 && y.val == 0) || (w.val == 0 && x.val == 0 && y.val == 1) || (w.val == 0 && x.val == 1 && y.val == 0) || (w.val == 0 && x.val == 1 && y.val == 1) || (w.val == 1 && x.val == 0 && y.val == 0) || (w.val == 1 && x.val == 0 && y.val == 1)) = true

theorem taqyid_consistent_4 :
    ∃ (F : KripkeFrame) (_ : FrameS5 F) (M : Model F), premise_0 M ∧ premise_1 M ∧ premise_2 M ∧ premise_3 M ∧ premise_4 M ∧ premise_5 M ∧ premise_6 M ∧ premise_7 M ∧ premise_8 M ∧ premise_9 M ∧ premise_10 M ∧ taqyid_premise_4 M := by
  refine ⟨taqyid_frame_4, ⟨by dsimp [taqyid_frame_4, finiteFrame]; decide⟩, taqyid_consistencyModel_4, ?_⟩
  simp only [taqyid_consistencyModel_4, taqyid_frame_4, finiteFrame, premise_0, premise_1, premise_2, premise_3, premise_4, premise_5, premise_6, premise_7, premise_8, premise_9, premise_10, taqyid_premise_4, NecessaryAt, Necessary, PerpetualAt, Perpetual, GeneralPossibleAt, GeneralPossible, SpecialPossible, Actual, Impossible]
  repeat' apply And.intro
  all_goals decide

/-- إثبات الدعوى [استحالة الكذب] بعد تقييد [شمول الكلام للعلم]. -/
theorem taqyid_valid_4 {F : KripkeFrame} (M : Model F)
    (hFrame : FrameS5 F)
    (h_premise_4 : premise_4 M) -- [حصر الصدق والكذب]
    (h_premise_5 : premise_5 M) -- [الكاذب مضمون]
    (h_taqyid_premise_4 : taqyid_premise_4 M)
    : claim_0 M := by
  simp only [premise_4, premise_5, taqyid_premise_4, claim_0, NecessaryAt, Necessary, PerpetualAt, Perpetual, GeneralPossibleAt, GeneralPossible, SpecialPossible, Actual, Impossible] at *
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
  | { intro _w; try have _hb_0 := h_premise_4 _w M.e_0; try have _hb_1 := h_premise_4 _w M.e_1; try have _hb_2 := h_premise_4 _w M.e_2; try have _hb_3 := h_premise_4 _w _e0; try have _hb_4 := h_premise_5 _w M.e_0; try have _hb_5 := h_premise_5 _w M.e_1; try have _hb_6 := h_premise_5 _w M.e_2; try have _hb_7 := h_premise_5 _w _e0; try have _hb_8 := h_taqyid_premise_4 _w M.e_0; try have _hb_9 := h_taqyid_premise_4 _w M.e_1; try have _hb_10 := h_taqyid_premise_4 _w M.e_2; try have _hb_11 := h_taqyid_premise_4 _w _e0; try clear h_premise_4; try clear h_premise_5; try clear h_taqyid_premise_4; first | { aesop; done } | { grind } | { simp_all; first | { aesop; done } | { grind } } | { tauto } }
  | { aesop; done }
  | { tauto }

end Razi.Texts.KalamNonDeception.IstihalatAlKadhib

-- Epistemic Axiom Audit (#print axioms)
#print axioms Razi.Texts.KalamNonDeception.IstihalatAlKadhib.premises_consistent
#print axioms Razi.Texts.KalamNonDeception.IstihalatAlKadhib.claim_0_valid
#print axioms Razi.Texts.KalamNonDeception.IstihalatAlKadhib.man_sanad_3
#print axioms Razi.Texts.KalamNonDeception.IstihalatAlKadhib.taqyid_consistent_4
#print axioms Razi.Texts.KalamNonDeception.IstihalatAlKadhib.taqyid_valid_4

end
