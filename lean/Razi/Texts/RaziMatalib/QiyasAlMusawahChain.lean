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
# `Razi.Texts.RaziMatalib.QiyasAlMusawahChain`

- **الكتاب:** الرسالة الشمسية في القواعد المنطقية والمطالب العالية : قياس المساواة
- **المصنّف:** نجم الدين علي بن عمر الكاتبي القزويني ( ت ٦٧٥ هـ ) والإمام فخر الدين الرازي
- **المتن:** قياس المساواة والمقدمة الغريبة في تعدّي نسبة الاحتياج
- **الإطار الموجه:** `S5` (إطار S5 (الضرورة العقلية السينوية-الرازية))

**Epistemic Notice:** Formal validity verified relative to explicit premise hypotheses and modal frame assumptions below. Zero `sorry`, zero custom global `axiom`s.
-/

namespace Razi.Texts.RaziMatalib.QiyasAlMusawahChain

structure Model (F : KripkeFrame) where
  /-- ذات: العالم -/
  e_0 : F.Entity
  /-- مفهوم: معلول أول -/
  P_0 : Concept F
  /-- مفهوم: سبب متوسط -/
  P_1 : Concept F
  /-- مفهوم: واجب الوجود -/
  P_2 : Concept F
  /-- علاقة: محتاج إلى -/
  R_0 : Relation F

/-- مقدمة: [كون العالم معلولا] (qiyas_al_musawah_chain.mntq) -/
def premise_0 {F : KripkeFrame} (M : Model F) : Prop :=
  (NecessaryAt F F.w0 (fun (w_0 : F.World) => (M.P_0 w_0 M.e_0)))

/-- مقدمة: [افتقار المعلول للوسيط] (qiyas_al_musawah_chain.mntq) -/
def premise_1 {F : KripkeFrame} (M : Model F) : Prop :=
  (NecessaryAt F F.w0 (fun (w_0 : F.World) => (∀ x_0 : F.Entity, ((M.P_0 w_0 x_0) → (∃ x_1 : F.Entity, ((M.P_1 w_0 x_1) ∧ (M.R_0 w_0 x_0 x_1)))))))

/-- مقدمة: [افتقار الوسيط للواجب] (qiyas_al_musawah_chain.mntq) -/
def premise_2 {F : KripkeFrame} (M : Model F) : Prop :=
  (NecessaryAt F F.w0 (fun (w_0 : F.World) => (∀ x_2 : F.Entity, ((M.P_1 w_0 x_2) → (∃ x_3 : F.Entity, ((M.P_2 w_0 x_3) ∧ (M.R_0 w_0 x_2 x_3)))))))

/-- قاعدة علاقة: [قياس المساواة في الاحتياج] (qiyas_al_musawah_chain.mntq) -/
def premise_3 {F : KripkeFrame} (M : Model F) : Prop :=
  (NecessaryAt F F.w0 (fun (w_0 : F.World) => (∀ x_4 : F.Entity, (∀ x_5 : F.Entity, (∀ x_6 : F.Entity, (((M.R_0 w_0 x_4 x_5) ∧ (M.R_0 w_0 x_5 x_6)) → (M.R_0 w_0 x_4 x_6)))))))

/-- دعوى: [انتهاء العالم بالمساواة إلى الواجب] (qiyas_al_musawah_chain.mntq) -/
def claim_0 {F : KripkeFrame} (M : Model F) : Prop :=
  (NecessaryAt F F.w0 (fun (w_0 : F.World) => (∃ x_7 : F.Entity, ((M.P_2 w_0 x_7) ∧ (M.R_0 w_0 M.e_0 x_7)))))

def consistencyFrame : KripkeFrame :=
  finiteFrame 1 1 (by decide) (by decide)
    (fun w1 w2 => (w1.val == 0 && w2.val == 0))
    (fun w1 w2 => (w1.val == 0 && w2.val == 0))
    (by decide) (by decide)

def consistencyModel : Model consistencyFrame where
  e_0 := ⟨0, by decide⟩
  P_0 := fun w x => ((w.val == 0 && x.val == 0)) = true
  P_1 := fun w x => ((w.val == 0 && x.val == 0)) = true
  P_2 := fun w x => ((w.val == 0 && x.val == 0)) = true
  R_0 := fun w x y => ((w.val == 0 && x.val == 0 && y.val == 0)) = true

/-- بوابة الاتساق الإلزامية (فحص الاتساق): المقدمات متسقة ولها نموذج كريبكي منتهٍ متحقق في الإطار المحدد. -/
theorem premises_consistent :
    ∃ (F : KripkeFrame) (_ : FrameS5 F) (M : Model F), premise_0 M ∧ premise_1 M ∧ premise_2 M ∧ premise_3 M := by
  refine ⟨consistencyFrame, ⟨by dsimp [consistencyFrame, finiteFrame]; decide⟩, consistencyModel, ?_⟩
  simp only [consistencyModel, consistencyFrame, finiteFrame, premise_0, premise_1, premise_2, premise_3, NecessaryAt, Necessary, PerpetualAt, Perpetual, GeneralPossibleAt, GeneralPossible, SpecialPossible, Actual, Impossible]
  repeat' apply And.intro
  all_goals decide

/-- إثبات اللزوم الصوري للدعوى [انتهاء العالم بالمساواة إلى الواجب] بناءً على الإطار `S5` والمقدمات الصريحة المستعملة فقط. -/
theorem claim_0_valid {F : KripkeFrame} (M : Model F)
    (hFrame : FrameS5 F)
    (h_premise_0 : premise_0 M) -- [كون العالم معلولا]
    (h_premise_1 : premise_1 M) -- [افتقار المعلول للوسيط]
    (h_premise_2 : premise_2 M) -- [افتقار الوسيط للواجب]
    (h_premise_3 : premise_3 M) -- [قياس المساواة في الاحتياج]
    : claim_0 M := by
  simp only [premise_0, premise_1, premise_2, premise_3, claim_0, NecessaryAt, Necessary, PerpetualAt, Perpetual, GeneralPossibleAt, GeneralPossible, SpecialPossible, Actual, Impossible] at *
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
  | { intro _w; try have _hb_0 := h_premise_0 _w; try have _hb_1 := h_premise_1 _w M.e_0; try have _hb_2 := h_premise_1 _w _e0; try have _hb_3 := h_premise_2 _w M.e_0; try have _hb_4 := h_premise_2 _w _e0; try have _hb_5 := h_premise_3 _w M.e_0; try have _hb_6 := h_premise_3 _w _e0; try clear h_premise_0; try clear h_premise_1; try clear h_premise_2; try clear h_premise_3; first | { aesop; done } | { grind } | { simp_all; first | { aesop; done } | { grind } } | { tauto } }
  | { aesop; done }
  | { tauto }

def man_frame_3 : KripkeFrame :=
  finiteFrame 1 2 (by decide) (by decide)
    (fun w1 w2 => (w1.val == 0 && w2.val == 0))
    (fun w1 w2 => (w1.val == 0 && w2.val == 0))
    (by decide) (by decide)

def man_countermodel_3 : Model man_frame_3 where
  e_0 := ⟨1, by decide⟩
  P_0 := fun w x => ((w.val == 0 && x.val == 0) || (w.val == 0 && x.val == 1)) = true
  P_1 := fun w x => ((w.val == 0 && x.val == 0)) = true
  P_2 := fun w x => ((w.val == 0 && x.val == 1)) = true
  R_0 := fun w x y => ((w.val == 0 && x.val == 0 && y.val == 0) || (w.val == 0 && x.val == 0 && y.val == 1) || (w.val == 0 && x.val == 1 && y.val == 0)) = true

/-- سند المنع على المقدمة [قياس المساواة في الاحتياج] عن الدعوى [انتهاء العالم بالمساواة إلى الواجب]: نموذج كريبكي منتهٍ متحقق في نواة Lean 4. -/
theorem man_sanad_3 :
    ∃ (F : KripkeFrame) (_ : FrameS5 F) (M : Model F), (premise_0 M ∧ premise_1 M ∧ premise_2 M) ∧ ¬ claim_0 M := by
  refine ⟨man_frame_3, ⟨by dsimp [man_frame_3, finiteFrame]; decide⟩, man_countermodel_3, ?_⟩
  simp only [man_countermodel_3, man_frame_3, finiteFrame, premise_0, premise_1, premise_2, claim_0, NecessaryAt, Necessary, PerpetualAt, Perpetual, GeneralPossibleAt, GeneralPossible, SpecialPossible, Actual, Impossible]
  repeat' apply And.intro
  all_goals decide

/-- قيد الحاشية (تقييد المقدمة [قياس المساواة في الاحتياج]) -/
def taqyid_premise_4 {F : KripkeFrame} (M : Model F) : Prop :=
  (NecessaryAt F F.w0 (fun (w_0 : F.World) => (∀ x_8 : F.Entity, (∀ x_9 : F.Entity, (∀ x_10 : F.Entity, (((M.R_0 w_0 x_8 x_9) ∧ (M.R_0 w_0 x_9 x_10)) → (M.R_0 w_0 x_8 x_10)))))))

def taqyid_frame_4 : KripkeFrame :=
  finiteFrame 1 1 (by decide) (by decide)
    (fun w1 w2 => (w1.val == 0 && w2.val == 0))
    (fun w1 w2 => (w1.val == 0 && w2.val == 0))
    (by decide) (by decide)

def taqyid_consistencyModel_4 : Model taqyid_frame_4 where
  e_0 := ⟨0, by decide⟩
  P_0 := fun w x => ((w.val == 0 && x.val == 0)) = true
  P_1 := fun w x => ((w.val == 0 && x.val == 0)) = true
  P_2 := fun w x => ((w.val == 0 && x.val == 0)) = true
  R_0 := fun w x y => ((w.val == 0 && x.val == 0 && y.val == 0)) = true

theorem taqyid_consistent_4 :
    ∃ (F : KripkeFrame) (_ : FrameS5 F) (M : Model F), premise_0 M ∧ premise_1 M ∧ premise_2 M ∧ taqyid_premise_4 M := by
  refine ⟨taqyid_frame_4, ⟨by dsimp [taqyid_frame_4, finiteFrame]; decide⟩, taqyid_consistencyModel_4, ?_⟩
  simp only [taqyid_consistencyModel_4, taqyid_frame_4, finiteFrame, premise_0, premise_1, premise_2, taqyid_premise_4, NecessaryAt, Necessary, PerpetualAt, Perpetual, GeneralPossibleAt, GeneralPossible, SpecialPossible, Actual, Impossible]
  repeat' apply And.intro
  all_goals decide

/-- إثبات الدعوى [انتهاء العالم بالمساواة إلى الواجب] بعد تقييد [قياس المساواة في الاحتياج]. -/
theorem taqyid_valid_4 {F : KripkeFrame} (M : Model F)
    (hFrame : FrameS5 F)
    (h_premise_0 : premise_0 M) -- [كون العالم معلولا]
    (h_premise_1 : premise_1 M) -- [افتقار المعلول للوسيط]
    (h_premise_2 : premise_2 M) -- [افتقار الوسيط للواجب]
    (h_taqyid_premise_4 : taqyid_premise_4 M)
    : claim_0 M := by
  simp only [premise_0, premise_1, premise_2, taqyid_premise_4, claim_0, NecessaryAt, Necessary, PerpetualAt, Perpetual, GeneralPossibleAt, GeneralPossible, SpecialPossible, Actual, Impossible] at *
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
  | { intro _w; try have _hb_0 := h_premise_0 _w; try have _hb_1 := h_premise_1 _w M.e_0; try have _hb_2 := h_premise_1 _w _e0; try have _hb_3 := h_premise_2 _w M.e_0; try have _hb_4 := h_premise_2 _w _e0; try have _hb_5 := h_taqyid_premise_4 _w M.e_0; try have _hb_6 := h_taqyid_premise_4 _w _e0; try clear h_premise_0; try clear h_premise_1; try clear h_premise_2; try clear h_taqyid_premise_4; first | { aesop; done } | { grind } | { simp_all; first | { aesop; done } | { grind } } | { tauto } }
  | { aesop; done }
  | { tauto }

end Razi.Texts.RaziMatalib.QiyasAlMusawahChain

-- Epistemic Axiom Audit (#print axioms)
#print axioms Razi.Texts.RaziMatalib.QiyasAlMusawahChain.premises_consistent
#print axioms Razi.Texts.RaziMatalib.QiyasAlMusawahChain.claim_0_valid
#print axioms Razi.Texts.RaziMatalib.QiyasAlMusawahChain.man_sanad_3
#print axioms Razi.Texts.RaziMatalib.QiyasAlMusawahChain.taqyid_consistent_4
#print axioms Razi.Texts.RaziMatalib.QiyasAlMusawahChain.taqyid_valid_4

end
