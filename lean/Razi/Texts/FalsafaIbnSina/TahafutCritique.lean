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
# `Razi.Texts.FalsafaIbnSina.TahafutCritique`

- **الكتاب:** تهافت الفلاسفة : كشف الخلل في متن الفلاسفة المشّائين
- **المصنّف:** حجة الإسلام الإمام أبو حامد محمد بن محمد الغزالي ( ت ٥٠٥ هـ )
- **المتن:** أصول قدم العالم وقاعدة الواحد لا يصدر عنه إلا واحد والعلم بالجزئيات على نحو كلي
- **الحاشية:** اعتراضات تهافت الفلاسفة ( المسائل ١ و٣ و١٣ ) على متن ابن سينا
- **الإطار الموجه:** `S5` (إطار S5 (الضرورة العقلية السينوية-الرازية))

**Epistemic Notice:** Formal validity verified relative to explicit premise hypotheses and modal frame assumptions below. Zero `sorry`, zero custom global `axiom`s.
-/

namespace Razi.Texts.FalsafaIbnSina.TahafutCritique

structure Model (F : KripkeFrame) where
  /-- ذات: الواجب -/
  e_0 : F.Entity
  /-- ذات: العالم -/
  e_1 : F.Entity
  /-- ذات: العقل الأول -/
  e_2 : F.Entity
  /-- ذات: الكسوف -/
  e_3 : F.Entity
  /-- مفهوم: جزئي متغير -/
  P_0 : Concept F
  /-- مفهوم: أزلي -/
  P_1 : Concept F
  /-- مفهوم: لا يتغير -/
  P_2 : Concept F
  /-- مفهوم: صادر عن الواجب -/
  P_3 : Concept F
  /-- مفهوم: معلول لعلة موجبة أزلية -/
  P_4 : Concept F
  /-- مفهوم: قديم -/
  P_5 : Concept F
  /-- مفهوم: واحد بسيط -/
  P_6 : Concept F
  /-- مفهوم: مباشر الصدور عن الواجب -/
  P_7 : Concept F
  /-- مفهوم: معلول واحد لا تكثر فيه -/
  P_8 : Concept F
  /-- مفهوم: متحقق -/
  P_9 : Concept F
  /-- مفهوم: موجبا لتغير الذات -/
  P_10 : Concept F
  /-- مفهوم: متغير الذات -/
  P_11 : Concept F
  /-- علاقة: يعلم علما متغيرا بـ -/
  R_0 : Relation F

/-- مقدمة: [تصريح ذات: الكسوف من جزئي متغير] (matn.mntq) -/
def premise_0 {F : KripkeFrame} (M : Model F) : Prop :=
  (NecessaryAt F F.w0 (fun (w_0 : F.World) => (M.P_0 w_0 M.e_3)))

/-- مقدمة: [أزلية الواجب وثباته] (matn.mntq) -/
def premise_1 {F : KripkeFrame} (M : Model F) : Prop :=
  (NecessaryAt F F.w0 (fun (w_0 : F.World) => ((M.P_1 w_0 M.e_0) ∧ (M.P_2 w_0 M.e_0))))

/-- مقدمة: [صدور العالم عن الواجب] (matn.mntq) -/
def premise_2 {F : KripkeFrame} (M : Model F) : Prop :=
  (NecessaryAt F F.w0 (fun (w_0 : F.World) => (M.P_3 w_0 M.e_1)))

/-- مقدمة: [العلية الموجبة بالذات] (matn.mntq) -/
def premise_3 {F : KripkeFrame} (M : Model F) : Prop :=
  (NecessaryAt F F.w0 (fun (w_0 : F.World) => (∀ x_0 : F.Entity, ((M.P_3 w_0 x_0) → (M.P_4 w_0 x_0)))))

/-- مقدمة: [تلازم العلة التامة والقدم] (matn.mntq) -/
def premise_4 {F : KripkeFrame} (M : Model F) : Prop :=
  (NecessaryAt F F.w0 (fun (w_0 : F.World) => (∀ x_1 : F.Entity, ((M.P_4 w_0 x_1) → (M.P_5 w_0 x_1)))))

/-- مقدمة: [بساطة الواجب] (matn.mntq) -/
def premise_5 {F : KripkeFrame} (M : Model F) : Prop :=
  (NecessaryAt F F.w0 (fun (w_0 : F.World) => (M.P_6 w_0 M.e_0)))

/-- مقدمة: [صدور العقل الأول] (matn.mntq) -/
def premise_6 {F : KripkeFrame} (M : Model F) : Prop :=
  (NecessaryAt F F.w0 (fun (w_0 : F.World) => (M.P_7 w_0 M.e_2)))

/-- مقدمة: [قاعدة الواحد] (matn.mntq) -/
def premise_7 {F : KripkeFrame} (M : Model F) : Prop :=
  (NecessaryAt F F.w0 (fun (w_0 : F.World) => (∀ x_2 : F.Entity, ((M.P_7 w_0 x_2) → (M.P_8 w_0 x_2)))))

/-- مقدمة: [تغير الكسوف بالإمكان الخاص] (matn.mntq) -/
def premise_8 {F : KripkeFrame} (M : Model F) : Prop :=
  ((GeneralPossibleAt F F.w0 (fun (w_0 : F.World) => (M.P_9 w_0 M.e_3))) ∧ (GeneralPossibleAt F F.w0 (fun (w_1 : F.World) => (¬ (M.P_9 w_1 M.e_3)))))

/-- مقدمة: [تغير الكسوف بالفعل] (matn.mntq) -/
def premise_9 {F : KripkeFrame} (M : Model F) : Prop :=
  (Actual (F := F) (fun (w_0 : F.World) => (M.P_9 w_0 M.e_3)))

/-- مقدمة: [تغير العلم بتغير المعلوم] (matn.mntq) -/
def premise_10 {F : KripkeFrame} (M : Model F) : Prop :=
  (NecessaryAt F F.w0 (fun (w_0 : F.World) => (∀ x_4 : F.Entity, (((M.P_0 w_0 x_4) ∧ (M.R_0 w_0 M.e_0 x_4)) → (M.P_10 w_0 x_4)))))

/-- مقدمة: [الموجب للتغير ينفي الثبات] (matn.mntq) -/
def premise_11 {F : KripkeFrame} (M : Model F) : Prop :=
  ((GeneralPossibleAt F F.w0 (fun (w_0 : F.World) => (∃ x_5 : F.Entity, (M.P_10 w_0 x_5)))) → (NecessaryAt F F.w0 (fun (w_1 : F.World) => (GeneralPossibleAt F w_1 (fun (w_2 : F.World) => (M.P_11 w_2 M.e_0))))))

/-- مقدمة: [تنزه الواجب عن التغير الذاتي] (matn.mntq) -/
def premise_12 {F : KripkeFrame} (M : Model F) : Prop :=
  (NecessaryAt F F.w0 (fun (w_0 : F.World) => (¬ (M.P_11 w_0 M.e_0))))

/-- دعوى: [قدم العالم] (matn.mntq) -/
def claim_0 {F : KripkeFrame} (M : Model F) : Prop :=
  (NecessaryAt F F.w0 (fun (w_0 : F.World) => (M.P_5 w_0 M.e_1)))

/-- دعوى: [انحصار الصدور في الواحد] (matn.mntq) -/
def claim_1 {F : KripkeFrame} (M : Model F) : Prop :=
  (NecessaryAt F F.w0 (fun (w_0 : F.World) => (∀ x_3 : F.Entity, ((M.P_7 w_0 x_3) → (M.P_8 w_0 x_3)))))

/-- دعوى: [نفي العلم بالجزئي المتغير] (matn.mntq) -/
def claim_2 {F : KripkeFrame} (M : Model F) : Prop :=
  (NecessaryAt F F.w0 (fun (w_0 : F.World) => (¬ (M.R_0 w_0 M.e_0 M.e_3))))

def consistencyFrame : KripkeFrame :=
  finiteFrame 2 1 (by decide) (by decide)
    (fun w1 w2 => (w1.val == 0 && w2.val == 0) || (w1.val == 0 && w2.val == 1) || (w1.val == 1 && w2.val == 0) || (w1.val == 1 && w2.val == 1))
    (fun w1 w2 => (w1.val == 0 && w2.val == 0) || (w1.val == 0 && w2.val == 1) || (w1.val == 1 && w2.val == 0) || (w1.val == 1 && w2.val == 1))
    (by decide) (by decide)

def consistencyModel : Model consistencyFrame where
  e_0 := ⟨0, by decide⟩
  e_1 := ⟨0, by decide⟩
  e_2 := ⟨0, by decide⟩
  e_3 := ⟨0, by decide⟩
  P_0 := fun w x => ((w.val == 0 && x.val == 0) || (w.val == 1 && x.val == 0)) = true
  P_1 := fun w x => ((w.val == 0 && x.val == 0) || (w.val == 1 && x.val == 0)) = true
  P_2 := fun w x => ((w.val == 0 && x.val == 0) || (w.val == 1 && x.val == 0)) = true
  P_3 := fun w x => ((w.val == 0 && x.val == 0) || (w.val == 1 && x.val == 0)) = true
  P_4 := fun w x => ((w.val == 0 && x.val == 0) || (w.val == 1 && x.val == 0)) = true
  P_5 := fun w x => ((w.val == 0 && x.val == 0) || (w.val == 1 && x.val == 0)) = true
  P_6 := fun w x => ((w.val == 0 && x.val == 0) || (w.val == 1 && x.val == 0)) = true
  P_7 := fun w x => ((w.val == 0 && x.val == 0) || (w.val == 1 && x.val == 0)) = true
  P_8 := fun w x => ((w.val == 0 && x.val == 0) || (w.val == 1 && x.val == 0)) = true
  P_9 := fun w x => ((w.val == 0 && x.val == 0)) = true
  P_10 := fun w x => (false) = true
  P_11 := fun w x => (false) = true
  R_0 := fun w x y => (false) = true

/-- بوابة الاتساق الإلزامية (فحص الاتساق): المقدمات متسقة ولها نموذج كريبكي منتهٍ متحقق في الإطار المحدد. -/
theorem premises_consistent :
    ∃ (F : KripkeFrame) (_ : FrameS5 F) (M : Model F), premise_0 M ∧ premise_1 M ∧ premise_2 M ∧ premise_3 M ∧ premise_4 M ∧ premise_5 M ∧ premise_6 M ∧ premise_7 M ∧ premise_8 M ∧ premise_9 M ∧ premise_10 M ∧ premise_11 M ∧ premise_12 M := by
  refine ⟨consistencyFrame, ⟨by dsimp [consistencyFrame, finiteFrame]; decide⟩, consistencyModel, ?_⟩
  simp only [consistencyModel, consistencyFrame, finiteFrame, premise_0, premise_1, premise_2, premise_3, premise_4, premise_5, premise_6, premise_7, premise_8, premise_9, premise_10, premise_11, premise_12, NecessaryAt, Necessary, PerpetualAt, Perpetual, GeneralPossibleAt, GeneralPossible, SpecialPossible, Actual, Impossible]
  repeat' apply And.intro
  all_goals decide

/-- إثبات اللزوم الصوري للدعوى [قدم العالم] بناءً على الإطار `S5` والمقدمات الصريحة المستعملة فقط. -/
theorem claim_0_valid {F : KripkeFrame} (M : Model F)
    (hFrame : FrameS5 F)
    (h_premise_2 : premise_2 M) -- [صدور العالم عن الواجب]
    (h_premise_3 : premise_3 M) -- [العلية الموجبة بالذات]
    (h_premise_4 : premise_4 M) -- [تلازم العلة التامة والقدم]
    : claim_0 M := by
  simp only [premise_2, premise_3, premise_4, claim_0, NecessaryAt, Necessary, PerpetualAt, Perpetual, GeneralPossibleAt, GeneralPossible, SpecialPossible, Actual, Impossible] at *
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
  let _ent_3 : F.Entity := M.e_3
  first
  | { grind }
  | { apply Classical.byContradiction; intro _h_neg; simp only [Classical.not_forall, not_exists, Classical.not_imp, Classical.not_not] at *; first | { grind } | { aesop; done } }
  | { repeat intro; razi_saturate; first | { razi_close_exists } | { grind } | { aesop; done } | { tauto } }
  | { intro _w; try have _hb_0 := h_premise_2 _w; try have _hb_1 := h_premise_3 _w M.e_0; try have _hb_2 := h_premise_3 _w M.e_1; try have _hb_3 := h_premise_3 _w M.e_2; try have _hb_4 := h_premise_3 _w M.e_3; try have _hb_5 := h_premise_3 _w _e0; try have _hb_6 := h_premise_4 _w M.e_0; try have _hb_7 := h_premise_4 _w M.e_1; try have _hb_8 := h_premise_4 _w M.e_2; try have _hb_9 := h_premise_4 _w M.e_3; try have _hb_10 := h_premise_4 _w _e0; try clear h_premise_2; try clear h_premise_3; try clear h_premise_4; first | { aesop; done } | { grind } | { simp_all; first | { aesop; done } | { grind } } | { tauto } }
  | { aesop; done }
  | { tauto }

/-- إثبات اللزوم الصوري للدعوى [انحصار الصدور في الواحد] بناءً على الإطار `S5` والمقدمات الصريحة المستعملة فقط. -/
theorem claim_1_valid {F : KripkeFrame} (M : Model F)
    (hFrame : FrameS5 F)
    (h_premise_7 : premise_7 M) -- [قاعدة الواحد]
    : claim_1 M := by
  simp only [premise_7, claim_1, NecessaryAt, Necessary, PerpetualAt, Perpetual, GeneralPossibleAt, GeneralPossible, SpecialPossible, Actual, Impossible] at *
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
  let _ent_3 : F.Entity := M.e_3
  first
  | { grind }
  | { apply Classical.byContradiction; intro _h_neg; simp only [Classical.not_forall, not_exists, Classical.not_imp, Classical.not_not] at *; first | { grind } | { aesop; done } }
  | { repeat intro; razi_saturate; first | { razi_close_exists } | { grind } | { aesop; done } | { tauto } }
  | { intro _w; try have _hb_0 := h_premise_7 _w M.e_0; try have _hb_1 := h_premise_7 _w M.e_1; try have _hb_2 := h_premise_7 _w M.e_2; try have _hb_3 := h_premise_7 _w M.e_3; try have _hb_4 := h_premise_7 _w _e0; try clear h_premise_7; first | { aesop; done } | { grind } | { simp_all; first | { aesop; done } | { grind } } | { tauto } }
  | { aesop; done }
  | { tauto }

/-- إثبات اللزوم الصوري للدعوى [نفي العلم بالجزئي المتغير] بناءً على الإطار `S5` والمقدمات الصريحة المستعملة فقط. -/
theorem claim_2_valid {F : KripkeFrame} (M : Model F)
    (hFrame : FrameS5 F)
    (h_premise_0 : premise_0 M) -- [تصريح ذات: الكسوف من جزئي متغير]
    (h_premise_10 : premise_10 M) -- [تغير العلم بتغير المعلوم]
    (h_premise_11 : premise_11 M) -- [الموجب للتغير ينفي الثبات]
    (h_premise_12 : premise_12 M) -- [تنزه الواجب عن التغير الذاتي]
    : claim_2 M := by
  simp only [premise_0, premise_10, premise_11, premise_12, claim_2, NecessaryAt, Necessary, PerpetualAt, Perpetual, GeneralPossibleAt, GeneralPossible, SpecialPossible, Actual, Impossible] at *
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
  let _ent_3 : F.Entity := M.e_3
  first
  | { grind }
  | { apply Classical.byContradiction; intro _h_neg; simp only [Classical.not_forall, not_exists, Classical.not_imp, Classical.not_not] at *; first | { grind } | { aesop; done } }
  | { repeat intro; razi_saturate; first | { razi_close_exists } | { grind } | { aesop; done } | { tauto } }
  | { intro _w; try have _hb_0 := h_premise_0 _w; try have _hb_1 := h_premise_10 _w M.e_0; try have _hb_2 := h_premise_10 _w M.e_1; try have _hb_3 := h_premise_10 _w M.e_2; try have _hb_4 := h_premise_10 _w M.e_3; try have _hb_5 := h_premise_10 _w _e0; try have _hb_6 := h_premise_11 _w; try have _hb_7 := h_premise_12 _w; try clear h_premise_0; try clear h_premise_10; try clear h_premise_11; try clear h_premise_12; first | { aesop; done } | { grind } | { simp_all; first | { aesop; done } | { grind } } | { tauto } }
  | { aesop; done }
  | { tauto }

def man_frame_4 : KripkeFrame :=
  finiteFrame 2 1 (by decide) (by decide)
    (fun w1 w2 => (w1.val == 0 && w2.val == 0) || (w1.val == 0 && w2.val == 1) || (w1.val == 1 && w2.val == 0) || (w1.val == 1 && w2.val == 1))
    (fun w1 w2 => (w1.val == 0 && w2.val == 0) || (w1.val == 0 && w2.val == 1) || (w1.val == 1 && w2.val == 0) || (w1.val == 1 && w2.val == 1))
    (by decide) (by decide)

def man_countermodel_4 : Model man_frame_4 where
  e_0 := ⟨0, by decide⟩
  e_1 := ⟨0, by decide⟩
  e_2 := ⟨0, by decide⟩
  e_3 := ⟨0, by decide⟩
  P_0 := fun w x => ((w.val == 0 && x.val == 0) || (w.val == 1 && x.val == 0)) = true
  P_1 := fun w x => ((w.val == 0 && x.val == 0) || (w.val == 1 && x.val == 0)) = true
  P_2 := fun w x => ((w.val == 0 && x.val == 0) || (w.val == 1 && x.val == 0)) = true
  P_3 := fun w x => ((w.val == 0 && x.val == 0) || (w.val == 1 && x.val == 0)) = true
  P_4 := fun w x => (false) = true
  P_5 := fun w x => (false) = true
  P_6 := fun w x => ((w.val == 0 && x.val == 0) || (w.val == 1 && x.val == 0)) = true
  P_7 := fun w x => ((w.val == 0 && x.val == 0) || (w.val == 1 && x.val == 0)) = true
  P_8 := fun w x => ((w.val == 0 && x.val == 0) || (w.val == 1 && x.val == 0)) = true
  P_9 := fun w x => ((w.val == 0 && x.val == 0)) = true
  P_10 := fun w x => (false) = true
  P_11 := fun w x => (false) = true
  R_0 := fun w x y => (false) = true

/-- سند المنع على المقدمة [العلية الموجبة بالذات] عن الدعوى [قدم العالم]: نموذج كريبكي منتهٍ متحقق في نواة Lean 4. -/
theorem man_sanad_4 :
    ∃ (F : KripkeFrame) (_ : FrameS5 F) (M : Model F), (premise_0 M ∧ premise_1 M ∧ premise_2 M ∧ premise_4 M ∧ premise_5 M ∧ premise_6 M ∧ premise_7 M ∧ premise_8 M ∧ premise_9 M ∧ premise_10 M ∧ premise_11 M ∧ premise_12 M) ∧ ¬ claim_0 M := by
  refine ⟨man_frame_4, ⟨by dsimp [man_frame_4, finiteFrame]; decide⟩, man_countermodel_4, ?_⟩
  simp only [man_countermodel_4, man_frame_4, finiteFrame, premise_0, premise_1, premise_2, premise_4, premise_5, premise_6, premise_7, premise_8, premise_9, premise_10, premise_11, premise_12, claim_0, NecessaryAt, Necessary, PerpetualAt, Perpetual, GeneralPossibleAt, GeneralPossible, SpecialPossible, Actual, Impossible]
  repeat' apply And.intro
  all_goals decide

def man_frame_5 : KripkeFrame :=
  finiteFrame 2 1 (by decide) (by decide)
    (fun w1 w2 => (w1.val == 0 && w2.val == 0) || (w1.val == 0 && w2.val == 1) || (w1.val == 1 && w2.val == 0) || (w1.val == 1 && w2.val == 1))
    (fun w1 w2 => (w1.val == 0 && w2.val == 0) || (w1.val == 0 && w2.val == 1) || (w1.val == 1 && w2.val == 0) || (w1.val == 1 && w2.val == 1))
    (by decide) (by decide)

def man_countermodel_5 : Model man_frame_5 where
  e_0 := ⟨0, by decide⟩
  e_1 := ⟨0, by decide⟩
  e_2 := ⟨0, by decide⟩
  e_3 := ⟨0, by decide⟩
  P_0 := fun w x => ((w.val == 0 && x.val == 0) || (w.val == 1 && x.val == 0)) = true
  P_1 := fun w x => ((w.val == 0 && x.val == 0) || (w.val == 1 && x.val == 0)) = true
  P_2 := fun w x => ((w.val == 0 && x.val == 0) || (w.val == 1 && x.val == 0)) = true
  P_3 := fun w x => ((w.val == 0 && x.val == 0) || (w.val == 1 && x.val == 0)) = true
  P_4 := fun w x => ((w.val == 0 && x.val == 0) || (w.val == 1 && x.val == 0)) = true
  P_5 := fun w x => ((w.val == 0 && x.val == 0) || (w.val == 1 && x.val == 0)) = true
  P_6 := fun w x => ((w.val == 0 && x.val == 0) || (w.val == 1 && x.val == 0)) = true
  P_7 := fun w x => ((w.val == 0 && x.val == 0) || (w.val == 1 && x.val == 0)) = true
  P_8 := fun w x => (false) = true
  P_9 := fun w x => ((w.val == 0 && x.val == 0)) = true
  P_10 := fun w x => (false) = true
  P_11 := fun w x => (false) = true
  R_0 := fun w x y => (false) = true

/-- سند المنع على المقدمة [قاعدة الواحد] عن الدعوى [انحصار الصدور في الواحد]: نموذج كريبكي منتهٍ متحقق في نواة Lean 4. -/
theorem man_sanad_5 :
    ∃ (F : KripkeFrame) (_ : FrameS5 F) (M : Model F), (premise_0 M ∧ premise_1 M ∧ premise_2 M ∧ premise_3 M ∧ premise_4 M ∧ premise_5 M ∧ premise_6 M ∧ premise_8 M ∧ premise_9 M ∧ premise_10 M ∧ premise_11 M ∧ premise_12 M) ∧ ¬ claim_1 M := by
  refine ⟨man_frame_5, ⟨by dsimp [man_frame_5, finiteFrame]; decide⟩, man_countermodel_5, ?_⟩
  simp only [man_countermodel_5, man_frame_5, finiteFrame, premise_0, premise_1, premise_2, premise_3, premise_4, premise_5, premise_6, premise_8, premise_9, premise_10, premise_11, premise_12, claim_1, NecessaryAt, Necessary, PerpetualAt, Perpetual, GeneralPossibleAt, GeneralPossible, SpecialPossible, Actual, Impossible]
  repeat' apply And.intro
  all_goals decide

def man_frame_6 : KripkeFrame :=
  finiteFrame 2 1 (by decide) (by decide)
    (fun w1 w2 => (w1.val == 0 && w2.val == 0) || (w1.val == 0 && w2.val == 1) || (w1.val == 1 && w2.val == 0) || (w1.val == 1 && w2.val == 1))
    (fun w1 w2 => (w1.val == 0 && w2.val == 0) || (w1.val == 0 && w2.val == 1) || (w1.val == 1 && w2.val == 0) || (w1.val == 1 && w2.val == 1))
    (by decide) (by decide)

def man_countermodel_6 : Model man_frame_6 where
  e_0 := ⟨0, by decide⟩
  e_1 := ⟨0, by decide⟩
  e_2 := ⟨0, by decide⟩
  e_3 := ⟨0, by decide⟩
  P_0 := fun w x => ((w.val == 0 && x.val == 0) || (w.val == 1 && x.val == 0)) = true
  P_1 := fun w x => ((w.val == 0 && x.val == 0) || (w.val == 1 && x.val == 0)) = true
  P_2 := fun w x => ((w.val == 0 && x.val == 0) || (w.val == 1 && x.val == 0)) = true
  P_3 := fun w x => ((w.val == 0 && x.val == 0) || (w.val == 1 && x.val == 0)) = true
  P_4 := fun w x => ((w.val == 0 && x.val == 0) || (w.val == 1 && x.val == 0)) = true
  P_5 := fun w x => ((w.val == 0 && x.val == 0) || (w.val == 1 && x.val == 0)) = true
  P_6 := fun w x => ((w.val == 0 && x.val == 0) || (w.val == 1 && x.val == 0)) = true
  P_7 := fun w x => ((w.val == 0 && x.val == 0) || (w.val == 1 && x.val == 0)) = true
  P_8 := fun w x => ((w.val == 0 && x.val == 0) || (w.val == 1 && x.val == 0)) = true
  P_9 := fun w x => ((w.val == 0 && x.val == 0)) = true
  P_10 := fun w x => (false) = true
  P_11 := fun w x => (false) = true
  R_0 := fun w x y => ((w.val == 0 && x.val == 0 && y.val == 0) || (w.val == 1 && x.val == 0 && y.val == 0)) = true

/-- سند المنع على المقدمة [تغير العلم بتغير المعلوم] عن الدعوى [نفي العلم بالجزئي المتغير]: نموذج كريبكي منتهٍ متحقق في نواة Lean 4. -/
theorem man_sanad_6 :
    ∃ (F : KripkeFrame) (_ : FrameS5 F) (M : Model F), (premise_0 M ∧ premise_1 M ∧ premise_2 M ∧ premise_3 M ∧ premise_4 M ∧ premise_5 M ∧ premise_6 M ∧ premise_7 M ∧ premise_8 M ∧ premise_9 M ∧ premise_11 M ∧ premise_12 M) ∧ ¬ claim_2 M := by
  refine ⟨man_frame_6, ⟨by dsimp [man_frame_6, finiteFrame]; decide⟩, man_countermodel_6, ?_⟩
  simp only [man_countermodel_6, man_frame_6, finiteFrame, premise_0, premise_1, premise_2, premise_3, premise_4, premise_5, premise_6, premise_7, premise_8, premise_9, premise_11, premise_12, claim_2, NecessaryAt, Necessary, PerpetualAt, Perpetual, GeneralPossibleAt, GeneralPossible, SpecialPossible, Actual, Impossible]
  repeat' apply And.intro
  all_goals decide

end Razi.Texts.FalsafaIbnSina.TahafutCritique

-- Epistemic Axiom Audit (#print axioms)
#print axioms Razi.Texts.FalsafaIbnSina.TahafutCritique.premises_consistent
#print axioms Razi.Texts.FalsafaIbnSina.TahafutCritique.claim_0_valid
#print axioms Razi.Texts.FalsafaIbnSina.TahafutCritique.claim_1_valid
#print axioms Razi.Texts.FalsafaIbnSina.TahafutCritique.claim_2_valid
#print axioms Razi.Texts.FalsafaIbnSina.TahafutCritique.man_sanad_4
#print axioms Razi.Texts.FalsafaIbnSina.TahafutCritique.man_sanad_5
#print axioms Razi.Texts.FalsafaIbnSina.TahafutCritique.man_sanad_6

end
