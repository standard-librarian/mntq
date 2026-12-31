import Razi.Core
import Mathlib.Tactic.Tauto
import Aesop

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false

open Razi.Core

/-!
# `Razi.Texts.RaziMatalib.TotalityOfContingents`

- **الكتاب:** المطالب العالية من العلم الإلهي
- **المصنّف:** الإمام فخر الدين الرازي
- **المتن:** مجموع الممكنات ومبدأ التركيب ( مغالطة هيوم–إدواردز )

**Epistemic Notice:** Formal validity verified relative to explicit premise hypotheses below. Zero `sorry`, zero custom global `axiom`s.
-/

namespace Razi.Texts.RaziMatalib.TotalityOfContingents

structure Model (F : KripkeFrame) where
  /-- ذات: مجموع الممكنات -/
  e_0 : F.Entity
  /-- ذات: جزء كوني -/
  e_1 : F.Entity
  /-- مفهوم: موجود -/
  P_0 : Concept F
  /-- مفهوم: واجب الوجود -/
  P_1 : Concept F
  /-- مفهوم: ممكن الوجود -/
  P_2 : Concept F
  /-- مفهوم: مركب من ممكنات -/
  P_3 : Concept F
  /-- مفهوم: خارج عن المجموع -/
  P_4 : Concept F
  /-- علاقة: محتاج إلى -/
  R_0 : Relation F

/-- مقدمة: [تصريح ذات: مجموع الممكنات من موجود] (totality_of_contingents.mntq) -/
def premise_0 {F : KripkeFrame} (M : Model F) : Prop :=
  (Necessary (F := F) (fun (w_0 : F.World) => (M.P_0 w_0 M.e_0)))

/-- مقدمة: [تصريح ذات: جزء كوني من موجود] (totality_of_contingents.mntq) -/
def premise_1 {F : KripkeFrame} (M : Model F) : Prop :=
  (Necessary (F := F) (fun (w_0 : F.World) => (M.P_0 w_0 M.e_1)))

/-- تقسيم: [حصر القسمة] (totality_of_contingents.mntq) -/
def premise_2 {F : KripkeFrame} (M : Model F) : Prop :=
  (Necessary (F := F) (fun (w_0 : F.World) => (∀ x_0 : F.Entity, ((M.P_0 w_0 x_0) → (((M.P_1 w_0 x_0) ∨ (M.P_2 w_0 x_0)) ∧ (¬ ((M.P_1 w_0 x_0) ∧ (M.P_2 w_0 x_0))))))))

/-- مقدمة: [إمكان الأجزاء] (totality_of_contingents.mntq) -/
def premise_3 {F : KripkeFrame} (M : Model F) : Prop :=
  (Necessary (F := F) (fun (w_0 : F.World) => (M.P_2 w_0 M.e_1)))

/-- مقدمة: [تركب المجموع من ممكنات] (totality_of_contingents.mntq) -/
def premise_4 {F : KripkeFrame} (M : Model F) : Prop :=
  (Necessary (F := F) (fun (w_0 : F.World) => (M.P_3 w_0 M.e_0)))

/-- مقدمة: [مبدأ التركيب] (totality_of_contingents.mntq) -/
def premise_5 {F : KripkeFrame} (M : Model F) : Prop :=
  (Necessary (F := F) (fun (w_0 : F.World) => (∀ x_1 : F.Entity, ((M.P_3 w_0 x_1) → (M.P_2 w_0 x_1)))))

/-- مقدمة: [افتقار المجموع الممكن لخارج] (totality_of_contingents.mntq) -/
def premise_6 {F : KripkeFrame} (M : Model F) : Prop :=
  (Necessary (F := F) (fun (w_0 : F.World) => (∀ x_2 : F.Entity, (((M.P_2 w_0 x_2) ∧ (M.P_3 w_0 x_2)) → (∃ x_3 : F.Entity, ((M.P_4 w_0 x_3) ∧ (M.R_0 w_0 x_2 x_3)))))))

/-- مقدمة: [وجوب الخارج عن المجموع] (totality_of_contingents.mntq) -/
def premise_7 {F : KripkeFrame} (M : Model F) : Prop :=
  (Necessary (F := F) (fun (w_0 : F.World) => (∀ x_4 : F.Entity, ((M.P_4 w_0 x_4) → (M.P_1 w_0 x_4)))))

/-- دعوى: [وجود واجب خارج عن المجموع] (totality_of_contingents.mntq) -/
def claim_0 {F : KripkeFrame} (M : Model F) : Prop :=
  (Necessary (F := F) (fun (w_0 : F.World) => (∃ x_5 : F.Entity, (M.P_4 w_0 x_5))))

def consistencyModel : Model (finiteFrame 1 2 (by decide) (by decide)) where
  e_0 := ⟨1, by decide⟩
  e_1 := ⟨1, by decide⟩
  P_0 := fun w x => ((w.val == 0 && x.val == 1)) = true
  P_1 := fun w x => ((w.val == 0 && x.val == 0)) = true
  P_2 := fun w x => ((w.val == 0 && x.val == 0) || (w.val == 0 && x.val == 1)) = true
  P_3 := fun w x => ((w.val == 0 && x.val == 0) || (w.val == 0 && x.val == 1)) = true
  P_4 := fun w x => ((w.val == 0 && x.val == 0)) = true
  R_0 := fun w x y => ((w.val == 0 && x.val == 0 && y.val == 0) || (w.val == 0 && x.val == 0 && y.val == 1) || (w.val == 0 && x.val == 1 && y.val == 0) || (w.val == 0 && x.val == 1 && y.val == 1)) = true

/-- بوابة الاتساق الإلزامية (فحص الاتساق): المقدمات متسقة ولها نموذج كريبكي منتهٍ متحقق. -/
theorem premises_consistent :
    ∃ (F : KripkeFrame) (M : Model F), premise_0 M ∧ premise_1 M ∧ premise_2 M ∧ premise_3 M ∧ premise_4 M ∧ premise_5 M ∧ premise_6 M ∧ premise_7 M := by
  refine ⟨finiteFrame 1 2 (by decide) (by decide), consistencyModel, ?_⟩
  simp only [consistencyModel, finiteFrame, premise_0, premise_1, premise_2, premise_3, premise_4, premise_5, premise_6, premise_7, Necessary, Perpetual, GeneralPossible, SpecialPossible, Actual, Impossible]
  repeat' apply And.intro
  all_goals decide

/-- إثبات اللزوم الصوري للدعوى [وجود واجب خارج عن المجموع] بناءً على المقدمات الصريحة المستعملة فقط. -/
theorem claim_0_valid {F : KripkeFrame} (M : Model F)
    (h_premise_4 : premise_4 M) -- [تركب المجموع من ممكنات]
    (h_premise_5 : premise_5 M) -- [مبدأ التركيب]
    (h_premise_6 : premise_6 M) -- [افتقار المجموع الممكن لخارج]
    : claim_0 M := by
  simp only [premise_4, premise_5, premise_6, claim_0, Necessary, Perpetual, GeneralPossible, SpecialPossible, Actual, Impossible] at *
  classical
  have _w0 : F.World := F.w0
  obtain ⟨_e0⟩ := F.nonempty_entity
  first
  | { grind }
  | { by_contra _h_neg; simp only [Classical.not_forall, not_exists, Classical.not_imp, Classical.not_not] at *; first | { grind } | { aesop; done } }
  | { intro _w; try have _hb_0 := h_premise_4 _w; try have _hb_1 := h_premise_5 _w M.e_0; try have _hb_2 := h_premise_5 _w M.e_1; try have _hb_3 := h_premise_5 _w _e0; try have _hb_4 := h_premise_6 _w M.e_0; try have _hb_5 := h_premise_6 _w M.e_1; try have _hb_6 := h_premise_6 _w _e0; try clear h_premise_4; try clear h_premise_5; try clear h_premise_6; first | { aesop; done } | { grind } | { simp_all; first | { aesop; done } | { grind } } | { tauto } }
  | { aesop; done }
  | { tauto }

def man_countermodel_3 : Model (finiteFrame 1 2 (by decide) (by decide)) where
  e_0 := ⟨1, by decide⟩
  e_1 := ⟨0, by decide⟩
  P_0 := fun w x => ((w.val == 0 && x.val == 0) || (w.val == 0 && x.val == 1)) = true
  P_1 := fun w x => ((w.val == 0 && x.val == 1)) = true
  P_2 := fun w x => ((w.val == 0 && x.val == 0)) = true
  P_3 := fun w x => ((w.val == 0 && x.val == 1)) = true
  P_4 := fun w x => (false) = true
  R_0 := fun w x y => ((w.val == 0 && x.val == 0 && y.val == 0) || (w.val == 0 && x.val == 0 && y.val == 1) || (w.val == 0 && x.val == 1 && y.val == 0) || (w.val == 0 && x.val == 1 && y.val == 1)) = true

/-- سند المنع على المقدمة [مبدأ التركيب] عن الدعوى [وجود واجب خارج عن المجموع]: نموذج كريبكي منتهٍ متحقق في نواة Lean 4. -/
theorem man_sanad_3 :
    ∃ (F : KripkeFrame) (M : Model F), (premise_0 M ∧ premise_1 M ∧ premise_2 M ∧ premise_3 M ∧ premise_4 M ∧ premise_6 M ∧ premise_7 M) ∧ ¬ claim_0 M := by
  refine ⟨finiteFrame 1 2 (by decide) (by decide), man_countermodel_3, ?_⟩
  simp only [man_countermodel_3, finiteFrame, premise_0, premise_1, premise_2, premise_3, premise_4, premise_6, premise_7, claim_0, Necessary, Perpetual, GeneralPossible, SpecialPossible, Actual, Impossible]
  repeat' apply And.intro
  all_goals decide

/-- قيد الحاشية (تقييد المقدمة [مبدأ التركيب]) -/
def taqyid_premise_4 {F : KripkeFrame} (M : Model F) : Prop :=
  (Necessary (F := F) (fun (w_0 : F.World) => (∀ x_6 : F.Entity, ((M.P_3 w_0 x_6) → (M.P_2 w_0 x_6)))))

def taqyid_consistencyModel_4 : Model (finiteFrame 1 2 (by decide) (by decide)) where
  e_0 := ⟨1, by decide⟩
  e_1 := ⟨1, by decide⟩
  P_0 := fun w x => ((w.val == 0 && x.val == 1)) = true
  P_1 := fun w x => ((w.val == 0 && x.val == 0)) = true
  P_2 := fun w x => ((w.val == 0 && x.val == 1)) = true
  P_3 := fun w x => ((w.val == 0 && x.val == 1)) = true
  P_4 := fun w x => ((w.val == 0 && x.val == 0)) = true
  R_0 := fun w x y => ((w.val == 0 && x.val == 0 && y.val == 0) || (w.val == 0 && x.val == 0 && y.val == 1) || (w.val == 0 && x.val == 1 && y.val == 0) || (w.val == 0 && x.val == 1 && y.val == 1)) = true

theorem taqyid_consistent_4 :
    ∃ (F : KripkeFrame) (M : Model F), premise_0 M ∧ premise_1 M ∧ premise_2 M ∧ premise_3 M ∧ premise_4 M ∧ premise_6 M ∧ premise_7 M ∧ taqyid_premise_4 M := by
  refine ⟨finiteFrame 1 2 (by decide) (by decide), taqyid_consistencyModel_4, ?_⟩
  simp only [taqyid_consistencyModel_4, finiteFrame, premise_0, premise_1, premise_2, premise_3, premise_4, premise_6, premise_7, taqyid_premise_4, Necessary, Perpetual, GeneralPossible, SpecialPossible, Actual, Impossible]
  repeat' apply And.intro
  all_goals decide

/-- إثبات الدعوى [وجود واجب خارج عن المجموع] بعد تقييد [مبدأ التركيب]. -/
theorem taqyid_valid_4 {F : KripkeFrame} (M : Model F)
    (h_premise_4 : premise_4 M) -- [تركب المجموع من ممكنات]
    (h_premise_6 : premise_6 M) -- [افتقار المجموع الممكن لخارج]
    (h_taqyid_premise_4 : taqyid_premise_4 M)
    : claim_0 M := by
  simp only [premise_4, premise_6, taqyid_premise_4, claim_0, Necessary, Perpetual, GeneralPossible, SpecialPossible, Actual, Impossible] at *
  classical
  have _w0 : F.World := F.w0
  obtain ⟨_e0⟩ := F.nonempty_entity
  first
  | { grind }
  | { by_contra _h_neg; simp only [Classical.not_forall, not_exists, Classical.not_imp, Classical.not_not] at *; first | { grind } | { aesop; done } }
  | { intro _w; try have _hb_0 := h_premise_4 _w; try have _hb_1 := h_premise_6 _w M.e_0; try have _hb_2 := h_premise_6 _w M.e_1; try have _hb_3 := h_premise_6 _w _e0; try have _hb_4 := h_taqyid_premise_4 _w M.e_0; try have _hb_5 := h_taqyid_premise_4 _w M.e_1; try have _hb_6 := h_taqyid_premise_4 _w _e0; try clear h_premise_4; try clear h_premise_6; try clear h_taqyid_premise_4; first | { aesop; done } | { grind } | { simp_all; first | { aesop; done } | { grind } } | { tauto } }
  | { aesop; done }
  | { tauto }

end Razi.Texts.RaziMatalib.TotalityOfContingents

-- Epistemic Axiom Audit (#print axioms)
#print axioms Razi.Texts.RaziMatalib.TotalityOfContingents.premises_consistent
#print axioms Razi.Texts.RaziMatalib.TotalityOfContingents.claim_0_valid
#print axioms Razi.Texts.RaziMatalib.TotalityOfContingents.man_sanad_3
#print axioms Razi.Texts.RaziMatalib.TotalityOfContingents.taqyid_consistent_4
#print axioms Razi.Texts.RaziMatalib.TotalityOfContingents.taqyid_valid_4
