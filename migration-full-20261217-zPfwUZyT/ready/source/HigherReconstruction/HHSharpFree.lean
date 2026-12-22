import HigherReconstruction.HHLinearResolved
import HigherReconstruction.HHBarNormalGrading

/-!
# §4 sharpness: a graded free right module with cells of varying degrees

The generators may be infinite in number. The module is a direct sum,
whereas its Hom into a target is represented by a product of coordinates.
-/
noncomputable section
namespace HigherReconstruction.HHSharp
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarBianchi HigherReconstruction.BarDesuspension
  HigherReconstruction.HHBarMap
  HigherReconstruction.HHArityCone
open scoped TensorProduct

universe u
variable {k I J Q R A V : Type u} [Field k] [Ring Q] [Algebra k Q] [Ring R] [Algebra k R]
  [AddCommGroup V] [Module k V]
  {M : Model k A R} {P : DGSide M Q}


namespace Free

def right (k Q I : Type u) [Field k] [Ring Q] [Algebra k Q] : RightAct k Q (I →₀ Q) where
  act := {
    toFun q := Finsupp.mapRange.linearMap (LinearMap.mulRight k q)
    map_add' a b := by
      apply LinearMap.ext
      intro x
      apply Finsupp.ext
      intro i
      exact mul_add (x i) a b
    map_smul' a b := by
      apply LinearMap.ext
      intro x
      apply Finsupp.ext
      intro i
      exact mul_smul_comm a (x i) b }
  one x := Finsupp.ext fun i => mul_one (x i)
  mul a b x := Finsupp.ext fun i => (mul_assoc (x i) a b).symm

theorem right_apply (k : Type u) [Field k] [Algebra k Q] (q : Q) (x : I →₀ Q) (i : I) :
    (right k Q I).act q x i = x i * q := rfl

theorem right_single (k : Type u) [Field k] [Algebra k Q] (q : Q) (i : I) (a : Q) :
    (right k Q I).act q (Finsupp.single i a) = Finsupp.single i (a*q) := by
  apply Finsupp.ext
  intro j
  by_cases e : j=i
  · subst j
    rw [right_apply,Finsupp.single_eq_same,Finsupp.single_eq_same]
  · rw [right_apply,Finsupp.single_eq_of_ne e,Finsupp.single_eq_of_ne e,zero_mul]

variable (P) (w : I → ℤ)
def weight (j : ℤ) : Submodule k (I →₀ Q) where
  carrier := {x | ∀ i, x i ∈ P.weight (j-w i)}
  zero_mem' _ := Submodule.zero_mem _
  add_mem' hx hy i := Submodule.add_mem _ (hx i) (hy i)
  smul_mem' a _ hx i := Submodule.smul_mem _ a (hx i)

theorem single_mem (i : I) {p : ℤ} {q : Q} (h : q ∈ P.weight p) :
    Finsupp.single i q ∈ weight P w (w i+p) := by
  intro j
  by_cases e : j=i
  · subst j
    rw [Finsupp.single_eq_same,add_sub_cancel_left]
    exact h
  · rw [Finsupp.single_eq_of_ne e]
    exact Submodule.zero_mem _

theorem gen_mem (i : I) : Finsupp.single i 1 ∈ weight P w (w i) := by
  simpa only [add_zero] using single_mem P w i P.one_weight

theorem act_mem {p j : ℤ} {x : I →₀ Q} {a : Q} (hx : x ∈ weight P w p)
    (ha : a ∈ P.weight j) :
    (right k Q I).act a x ∈ weight P w (p+j) := by
  intro i
  rw [right_apply,show p+j-w i = p-w i+j by omega]
  exact P.mul_grade (hx i) ha

theorem spans : (⨆ j, weight P w j) = ⊤ := by
  apply top_unique
  intro x htop
  clear htop
  induction x using Finsupp.induction_linear with
  | zero => exact Submodule.zero_mem _
  | add _ _ h h' => exact Submodule.add_mem _ h h'
  | single i a =>
    have h : a ∈ ⨆ j, P.weight j := by rw [P.weight_spans];trivial
    refine Submodule.iSup_induction P.weight (motive := fun z =>
      Finsupp.single i z ∈ ⨆ j, weight P w j) h ?_ ?_ ?_
    · exact fun p z hz => (le_iSup (weight P w) (w i+p)) (single_mem P w i hz)
    · simp
    · intro z y r v
      rw [Finsupp.single_add]
      exact Submodule.add_mem _ r v

variable {P} (U : RightAct k Q V) (r : I → V)

def extend : (I →₀ Q) →ₗ[k] V := Finsupp.lsum k (fun i => U.act.flip (r i))

theorem extend_single (i : I) (q : Q) :
    extend U r (Finsupp.single i q) = U.act q (r i) := by
  rw [extend,Finsupp.lsum_single,LinearMap.flip_apply]

theorem extend_gen (i : I) : extend U r (Finsupp.single i 1) = r i := by
  rw [extend_single,U.one]

theorem extend_right (x : I →₀ Q) (q : Q) :
    extend U r ((right k Q I).act q x) = U.act q (extend U r x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h g => simp only [map_add,h,g]
  | single i a => rw [right_single,extend_single,extend_single,U.mul]

variable (Y : Target P V)
theorem extend_grade {p : ℤ} (g : ∀ i, r i ∈ Y.weight (w i+p))
    {j : ℤ} {x : I →₀ Q} (hx : x ∈ weight P w j) :
    extend Y.action r x ∈ Y.weight (j+p) := by
  rw [extend,Finsupp.lsum_apply,Finsupp.sum]
  apply Submodule.sum_mem
  intro i _
  rw [LinearMap.flip_apply, show j+p = (w i+p)+(j-w i) by omega]
  exact Y.act_weight (g i) (hx i)

end Free

end HigherReconstruction.HHSharp
