import HigherReconstruction.HHPrimitiveEvaluation

/-!
# §4 critical sequence: the lower subcomplex and its first missing component

With q = -d, n = d-1, a word from P_{d-2} has *all* letters of
suspended degree ≥ q+1. We use the image of the real bar projection.
This is not a bound on the total weight or length of the word.
-/
noncomputable section
namespace HigherReconstruction.HHPrimitive
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarBianchi HigherReconstruction.BarDesuspension
  HigherReconstruction.BarStageRestriction HigherReconstruction.BarNormalizedDefect
  HigherReconstruction.BarConcreteLifting HigherReconstruction.HHBarMap
  HigherReconstruction.HHArityCone
open scoped TensorProduct

universe u
variable {k R A B X : Type u} [Field k] [Ring R] [Algebra k R] [AddCommGroup X] [Module k X]
  {q p : ℤ} {M : Model k A R} {N : Model k B R} {D : Actions k R X}


def Below (M : Model k A R) (q : ℤ) (z : cochains k X M.g M.u p) : Prop :=
  z.val.comp (stage M.g (q+1)) = z.val

theorem below_iff (z : cochains k X M.g M.u p) : Below M q z ↔
    ∀ w, ¬ Retained M.g (q+1) w → z.val (word w) = 0 := by
  constructor
  · intro h w hw
    have hz := LinearMap.congr_fun h (word w)
    rw [LinearMap.comp_apply,stage_word_drop _ _ _ hw,map_zero] at hz
    exact hz.symm
  · intro h
    apply ext_word
    intro w
    rw [LinearMap.comp_apply]
    by_cases keep : Retained M.g (q+1) w
    · rw [stage_word_keep _ _ _ keep]
    · rw [stage_word_drop _ _ _ keep,map_zero,h w keep]

theorem dropped {g : A → ℤ} {w : List A} (hw : ¬ Retained g (q+1) w) :
    ∃ a ∈ w, g a ≤ q := by
  by_contra! h
  exact hw fun a ha => h a ha

theorem below_early (z : cochains k X M.g M.u p) (hp : p < -q) : Below M q z := by
  apply (below_iff z).mpr
  intro w hw
  obtain ⟨a,ha,wt⟩ := dropped hw
  have bound := degree_mem_bound M.g M.nonpos ha
  have pos := List.length_pos_of_mem ha
  exact mem_cochains.mp z.property w (.inr (by omega))

theorem below_critical (z : cochains k X M.g M.u (-q)) :
    Below M q z ↔ evOne z = 0 := by
  constructor
  · intro low
    apply LinearMap.ext
    intro x
    have killed : stage M.g (q+1) (letter (out k M.g q x)) = 0 := by
      change diagonal (letterCut M.g (q+1)) (letter (out k M.g q x)) = 0
      rw [diagonal_letter,letterCut_killed _ _ _ (fun a ha => by
        have := out_weight x ha
        omega), map_zero]
    have eq := LinearMap.congr_fun low (letter (out k M.g q x))
    rw [LinearMap.comp_apply,killed,map_zero] at eq
    exact eq.symm
  · intro hz
    apply (below_iff z).mpr
    intro w hw
    by_cases good : degree M.g w = - -q
    · obtain ⟨a,ha,wt⟩ := dropped hw
      have bound := degree_mem_bound M.g M.nonpos ha
      have pos := List.length_pos_of_mem ha
      obtain ⟨b,rfl⟩ := List.length_eq_one_iff.mp (show w.length = 1 by omega)
      simp [degree] at good
      have mem : Finsupp.single b (1:k) ∈ Top k M.g q := by
        apply (Finsupp.mem_supported k _).mpr
        intro a ha
        exact (congrArg M.g ((Finsupp.mem_support_single a b (1:k)).mp ha).1).trans good
      have eq := LinearMap.congr_fun hz ⟨_, mem⟩
      change z.val (letter (Finsupp.single b 1)) = 0 at eq
      rwa [letter_single,one_smul] at eq
    · exact mem_cochains.mp z.property w (.inr good)

theorem tau_stage (M : Model k A R) (deep : q ≤ -2) :
    M.τ.comp (stage M.g (q+1)) = M.τ := by
  apply ext_word
  intro w
  rw [LinearMap.comp_apply]
  by_cases keep : Retained M.g (q+1) w
  · rw [stage_word_keep _ _ _ keep]
  rw [stage_word_drop _ _ _ keep,map_zero,Model.τ_word]
  cases w with
  | nil => rfl
  | cons a l =>
    cases l with
    | nil =>
      have h : M.g a ≠ -1 := fun ha => keep (by simp [Retained,ha]; omega)
      exact (M.projGrade _ h).symm
    | cons => rfl

theorem parity_stage (g : A → ℤ) (r : ℤ) :
    (parity (k := k) g).comp (stage g r) = (stage g r).comp (parity g) := by
  apply ext_word
  intro w
  rw [LinearMap.comp_apply,LinearMap.comp_apply,parity_word,map_smul]
  by_cases keep : Retained g r w
  · rw [stage_word_keep _ _ _ keep,parity_word]
  · rw [stage_word_drop _ _ _ keep,map_zero,smul_zero]

theorem below_d (minimal : ∀ a, M.m [a] = 0) (deep : q ≤ -2)
    (z : cochains k X M.g M.u p) (hz : Below M q z) :
    Below M q (d M D p z) := by
  let π := stage (k := k) M.g (q+1)
  have ht : M.τ.comp π = M.τ := tau_stage M deep
  have he : (z.val.comp M.b).comp π = z.val.comp M.b := by
    have h : π.comp M.b = (barOnStage M.g (q+1) M.m).comp π :=
      stage_bar M.g (q+1) M.m M.nonpos minimal M.grade
    have fixed : (π.comp M.b).comp π = π.comp M.b := by
      rw [h, LinearMap.comp_assoc,show π.comp π = π from stage_idempotent _ _]
    have ze : z.val.comp π = z.val := hz
    rw [← ze]
    exact LinearMap.ext fun x => congrArg z.val (LinearMap.congr_fun fixed x)
  have hp : (z.val.comp (parity M.g)).comp π = z.val.comp (parity M.g) := by
    rw [LinearMap.comp_assoc,show (parity M.g).comp π = π.comp (parity M.g) from parity_stage _ _,
      ← LinearMap.comp_assoc,show z.val.comp π = z.val from hz]
  change (delta M D z.val).comp π = delta M D z.val
  have hc : Coal π := stage_coal _ _
  rw [delta_eq,LinearMap.sub_comp,LinearMap.add_comp,he,conv_pre _ _ _ hc,conv_pre _ _ _ hc,
      ht,hp,show z.val.comp π = z.val from hz]

theorem below_pull {f : Arrays k A B} (gr : Graded M.g N.g f) (st : Strict M.u N.u f)
    (z : cochains k X N.g N.u p) (hz : Below N q z) :
    Below M q (pull gr st p z) := by
  change (z.val.comp (expand f)).comp (stage M.g (q+1)) = z.val.comp (expand f)
  have h : (stage N.g (q+1)).comp (expand f) =
      (expand (truncateTaylor N.g (q+1) f)).comp (stage M.g (q+1)) :=
    lower_taylor_diagram _ _ _ _ M.nonpos gr
  unfold Below at hz
  have fixed : ((stage N.g (q+1)).comp (expand f)).comp (stage M.g (q+1)) =
      (stage N.g (q+1)).comp (expand f) := by
    rw [h, LinearMap.comp_assoc, stage_idempotent]
  rw [← hz]
  exact LinearMap.ext fun x => congrArg z.val (LinearMap.congr_fun fixed x)

#print axioms below_early
#print axioms below_critical
#print axioms below_d
#print axioms below_pull
end HigherReconstruction.HHPrimitive

