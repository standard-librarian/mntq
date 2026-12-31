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
# `Razi.Texts.RaziMatalib.BareIdentityVsTarjih`

- **الكتاب:** المطالب العالية من العلم الإلهي ( ج١ — إبطال الترجيح بلا مرجّح )
- **المصنّف:** الإمام فخر الدين محمد بن عمر الرازي ( ت ٦٠٦ هـ )
- **المتن:** الهوية المجردة ( أ = أ ) مقابل مبدأ امتناع الترجيح بلا مرجّح
- **الإطار الموجه:** `S5` (إطار S5 (الضرورة العقلية السينوية–الرازية))

**Epistemic Notice:** Formal validity verified relative to explicit premise hypotheses and modal frame assumptions below. Zero `sorry`, zero custom global `axiom`s.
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
  (NecessaryAt F F.w0 (fun (w_0 : F.World) => (M.e_0 = M.e_0)))

/-- مقدمة: [عدم التناقض] (bare_identity_vs_tarjih.mntq) -/
def premise_1 {F : KripkeFrame} (M : Model F) : Prop :=
  (NecessaryAt F F.w0 (fun (w_0 : F.World) => (∀ x_0 : F.Entity, ((M.P_0 w_0 x_0) → (¬ ((M.P_0 w_0 x_0) ∧ (¬ (M.P_0 w_0 x_0))))))))

/-- مقدمة: [إمكان العالم الخاص] (bare_identity_vs_tarjih.mntq) -/
def premise_2 {F : KripkeFrame} (M : Model F) : Prop :=
  ((GeneralPossibleAt F F.w0 (fun (w_0 : F.World) => (M.P_0 w_0 M.e_0))) ∧ (GeneralPossibleAt F F.w0 (fun (w_1 : F.World) => (¬ (M.P_0 w_1 M.e_0)))))

/-- مقدمة: [تحقق العالم بالفعل] (bare_identity_vs_tarjih.mntq) -/
def premise_3 {F : KripkeFrame} (M : Model F) : Prop :=
  (Actual (F := F) (fun (w_0 : F.World) => (M.P_0 w_0 M.e_0)))

/-- دعوى: [وجود مرجح للعالم] (bare_identity_vs_tarjih.mntq) -/
def claim_0 {F : KripkeFrame} (M : Model F) : Prop :=
  (Actual (F := F) (fun (w_0 : F.World) => (∃ x_1 : F.Entity, ((M.P_1 w_0 x_1) ∧ (M.R_0 w_0 M.e_0 x_1)))))

def consistencyFrame : KripkeFrame :=
  finiteFrame 2 1 (by decide) (by decide)
    (fun w1 w2 => (w1.val == 0 && w2.val == 0) || (w1.val == 0 && w2.val == 1) || (w1.val == 1 && w2.val == 0) || (w1.val == 1 && w2.val == 1))
    (fun w1 w2 => (w1.val == 0 && w2.val == 0) || (w1.val == 0 && w2.val == 1) || (w1.val == 1 && w2.val == 0) || (w1.val == 1 && w2.val == 1))
    (by decide) (by decide)

def consistencyModel : Model consistencyFrame where
  e_0 := ⟨0, by decide⟩
  P_0 := fun w x => ((w.val == 0 && x.val == 0)) = true
  P_1 := fun w x => (false) = true
  R_0 := fun w x y => (false) = true

/-- بوابة الاتساق الإلزامية (فحص الاتساق): المقدمات متسقة ولها نموذج كريبكي منتهٍ متحقق في الإطار المحدد. -/
theorem premises_consistent :
    ∃ (F : KripkeFrame) (_ : FrameS5 F) (M : Model F), premise_0 M ∧ premise_1 M ∧ premise_2 M ∧ premise_3 M := by
  refine ⟨consistencyFrame, ⟨by dsimp [consistencyFrame, finiteFrame]; decide⟩, consistencyModel, ?_⟩
  simp only [consistencyModel, consistencyFrame, finiteFrame, premise_0, premise_1, premise_2, premise_3, NecessaryAt, Necessary, PerpetualAt, Perpetual, GeneralPossibleAt, GeneralPossible, SpecialPossible, Actual, Impossible]
  repeat' apply And.intro
  all_goals decide

def naqd_frame_0 : KripkeFrame :=
  finiteFrame 2 1 (by decide) (by decide)
    (fun w1 w2 => (w1.val == 0 && w2.val == 0) || (w1.val == 0 && w2.val == 1) || (w1.val == 1 && w2.val == 0) || (w1.val == 1 && w2.val == 1))
    (fun w1 w2 => (w1.val == 0 && w2.val == 0) || (w1.val == 0 && w2.val == 1) || (w1.val == 1 && w2.val == 0) || (w1.val == 1 && w2.val == 1))
    (by decide) (by decide)

def naqd_countermodel_0 : Model naqd_frame_0 where
  e_0 := ⟨0, by decide⟩
  P_0 := fun w x => ((w.val == 0 && x.val == 0)) = true
  P_1 := fun w x => (false) = true
  R_0 := fun w x y => ((w.val == 0 && x.val == 0 && y.val == 0) || (w.val == 1 && x.val == 0 && y.val == 0)) = true

/-- نقض آلي (نموذج كريبكي مضاد في الإطار `S5`): تحقق جميع المقدمات مع بطلان الدعوى [وجود مرجح للعالم]. -/
theorem naqd_claim_0_refuted :
    ∃ (F : KripkeFrame) (_ : FrameS5 F) (M : Model F), (premise_0 M ∧ premise_1 M ∧ premise_2 M ∧ premise_3 M) ∧ ¬ claim_0 M := by
  refine ⟨naqd_frame_0, ⟨by dsimp [naqd_frame_0, finiteFrame]; decide⟩, naqd_countermodel_0, ?_⟩
  simp only [naqd_countermodel_0, naqd_frame_0, finiteFrame, premise_0, premise_1, premise_2, premise_3, claim_0, NecessaryAt, Necessary, PerpetualAt, Perpetual, GeneralPossibleAt, GeneralPossible, SpecialPossible, Actual, Impossible]
  repeat' apply And.intro
  all_goals decide

end Razi.Texts.RaziMatalib.BareIdentityVsTarjih

-- Epistemic Axiom Audit (#print axioms)
#print axioms Razi.Texts.RaziMatalib.BareIdentityVsTarjih.premises_consistent
#print axioms Razi.Texts.RaziMatalib.BareIdentityVsTarjih.naqd_claim_0_refuted

end
