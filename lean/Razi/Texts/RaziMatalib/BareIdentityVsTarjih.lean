import Razi.Core
import Mathlib.Tactic.Tauto
import Aesop

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false

open Razi.Core

/-!
# `Razi.Texts.RaziMatalib.BareIdentityVsTarjih`

- **الكتاب:** المطالب العالية من العلم الإلهي
- **المصنّف:** الإمام فخر الدين الرازي
- **المتن:** الهوية المجردة ( أ = أ ) مقابل مبدأ امتناع الترجيح بلا مرجّح

**Epistemic Notice:** Formal validity verified relative to explicit premise hypotheses below. Zero `sorry`, zero custom global `axiom`s.
-/

namespace Razi.Texts.RaziMatalib.BareIdentityVsTarjih

structure Model (F : KripkeFrame) where
  /-- ذات: العالم -/
  e_0 : F.Entity
  /-- مفهوم: موجود -/
  P_0 : Concept F
  /-- مفهوم: مرجّح -/
  P_1 : Concept F
  /-- علاقة: محتاج إلى -/
  R_0 : Relation F

/-- مقدمة: [قانون الهوية] (bare_identity_vs_tarjih.mntq) -/
def premise_0 {F : KripkeFrame} (M : Model F) : Prop :=
  (Necessary (F := F) (fun (w_0 : F.World) => (M.e_0 = M.e_0)))

/-- مقدمة: [عدم التناقض] (bare_identity_vs_tarjih.mntq) -/
def premise_1 {F : KripkeFrame} (M : Model F) : Prop :=
  (Necessary (F := F) (fun (w_0 : F.World) => (∀ x_0 : F.Entity, ((M.P_0 w_0 x_0) → (¬ ((M.P_0 w_0 x_0) ∧ (¬ (M.P_0 w_0 x_0))))))))

/-- مقدمة: [إمكان العالم الخاص] (bare_identity_vs_tarjih.mntq) -/
def premise_2 {F : KripkeFrame} (M : Model F) : Prop :=
  ((GeneralPossible (F := F) (fun (w_0 : F.World) => (M.P_0 w_0 M.e_0))) ∧ (GeneralPossible (F := F) (fun (w_1 : F.World) => (¬ (M.P_0 w_1 M.e_0)))))

/-- مقدمة: [تحقق العالم بالفعل] (bare_identity_vs_tarjih.mntq) -/
def premise_3 {F : KripkeFrame} (M : Model F) : Prop :=
  (Actual (F := F) (fun (w_0 : F.World) => (M.P_0 w_0 M.e_0)))

/-- دعوى: [وجود مرجح للعالم] (bare_identity_vs_tarjih.mntq) -/
def claim_0 {F : KripkeFrame} (M : Model F) : Prop :=
  (Actual (F := F) (fun (w_0 : F.World) => (∃ x_1 : F.Entity, ((M.P_1 w_0 x_1) ∧ (M.R_0 w_0 M.e_0 x_1)))))

def consistencyModel : Model (finiteFrame 2 1 (by decide) (by decide)) where
  e_0 := ⟨0, by decide⟩
  P_0 := fun w x => ((w.val == 0 && x.val == 0)) = true
  P_1 := fun w x => (false) = true
  R_0 := fun w x y => (false) = true

/-- بوابة الاتساق الإلزامية (فحص الاتساق): المقدمات متسقة ولها نموذج كريبكي منتهٍ متحقق. -/
theorem premises_consistent :
    ∃ (F : KripkeFrame) (M : Model F), premise_0 M ∧ premise_1 M ∧ premise_2 M ∧ premise_3 M := by
  refine ⟨finiteFrame 2 1 (by decide) (by decide), consistencyModel, ?_⟩
  simp only [consistencyModel, finiteFrame, premise_0, premise_1, premise_2, premise_3, Necessary, Perpetual, GeneralPossible, SpecialPossible, Actual, Impossible]
  repeat' apply And.intro
  all_goals decide

def naqd_countermodel_0 : Model (finiteFrame 2 1 (by decide) (by decide)) where
  e_0 := ⟨0, by decide⟩
  P_0 := fun w x => ((w.val == 0 && x.val == 0)) = true
  P_1 := fun w x => (false) = true
  R_0 := fun w x y => (false) = true

/-- نقض آلي (نموذج كريبكي مضاد): تحقق جميع المقدمات مع بطلان الدعوى [وجود مرجح للعالم]. -/
theorem naqd_claim_0_refuted :
    ∃ (F : KripkeFrame) (M : Model F), (premise_0 M ∧ premise_1 M ∧ premise_2 M ∧ premise_3 M) ∧ ¬ claim_0 M := by
  refine ⟨finiteFrame 2 1 (by decide) (by decide), naqd_countermodel_0, ?_⟩
  simp only [naqd_countermodel_0, finiteFrame, premise_0, premise_1, premise_2, premise_3, claim_0, Necessary, Perpetual, GeneralPossible, SpecialPossible, Actual, Impossible]
  repeat' apply And.intro
  all_goals decide

end Razi.Texts.RaziMatalib.BareIdentityVsTarjih

-- Epistemic Axiom Audit (#print axioms)
#print axioms Razi.Texts.RaziMatalib.BareIdentityVsTarjih.premises_consistent
#print axioms Razi.Texts.RaziMatalib.BareIdentityVsTarjih.naqd_claim_0_refuted
