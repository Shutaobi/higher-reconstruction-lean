import HigherReconstruction.GCMonomial
import HigherReconstruction.GCInduction

/-!
# The insertion at the unit equals dCyc on every completed series
-/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Jacobi
open HigherReconstruction.CompletedFiltration
open HigherReconstruction.Moser
open HigherReconstruction.CompletedPathProduct (sumCuts sumCuts_congr sumCuts_zero
  sumCuts_only_first wordDegree sumCuts_add sumCuts_mul_left sumCuts_mul_right)
open scoped TensorProduct Classical
universe u
variable {k J : Type u} [Field k]

namespace Chain
open Substitution
variable {K : Type u} [Fintype J] [Fintype K]

omit [Fintype J] in
theorem vanish_piece (x : Free k J) {n : ℕ} (hx : Van n x) (m : ℕ) (hm : m < n) :
    (asFormal x).val m = 0 := by
  apply Finsupp.ext
  intro w
  by_cases h : w.length = m
  · subst m
    exact hx w hm
  · exact homogeneous_support ((asFormal x).property m) (by rwa [weightLength])

def derivMap (k : Type u) [Field k] (i : J) : Free k J →ₗ[k] Free k J where
  toFun x := (⟨dCyc (order J) i (asFormal x).val,
    dCyc_graded _ (asFormal x).property⟩ : Formal k J)
  map_add' := by
    intro x y
    apply Subtype.ext
    exact funext fun _ => map_add _ _ _
  map_smul' := by
    intro r x
    apply Subtype.ext
    exact funext fun n => map_smul (deriv k i) r ((asFormal x).val (n+1))

omit [Fintype J] in
theorem deriv_bound (i : J) (x : Free k J) {n : ℕ} (hx : Van (n+1) x) :
    Van n (derivMap k i x) := by
  intro w hw
  change deriv k i ((asFormal x).val (w.length+1)) w = 0
  rw [vanish_piece x hx _ (by omega),map_zero];rfl

def truncate (n : ℕ) (x : Free k J) : Free k J :=
  ∑ w ∈ short J n, c k w x • mono k w

theorem truncate_close (n : ℕ) (x : Free k J) : Van n (x-truncate n x) := by
  intro w hw
  rw [map_sub,truncate,map_sum,Finset.sum_eq_single_of_mem w ((short_iff _ _).mpr hw)]
  · rw [map_smul,mono_eval,if_pos rfl,smul_eq_mul,mul_one,sub_self]
  · intro y _ hy
    rw [map_smul,mono_eval,if_neg (Ne.symm hy),smul_zero]

theorem cyclic_truncate (i : J) (x : Free k J) (n : ℕ) :
    D i (truncate n x) 1 = derivMap k i (truncate n x) := by
  change marked k i (truncate n x) 1 = _
  rw [truncate,map_sum,LinearMap.sum_apply,map_sum]
  apply Finset.sum_congr rfl
  intro v _
  rw [map_smul,LinearMap.smul_apply,map_smul]
  exact congrArg (fun a : Free k J => c k v x • a) (Subtype.ext (cyclic_mono k i v))

theorem cyclic (i : J) (x : Free k J) : D i x 1 = derivMap k i x := by
  refine extend_eq (f:=fun x => D i x 1) (g:=derivMap k i) ?_ ?_ x
    (fun n => ⟨_,cyclic_truncate i x n,truncate_close n x⟩)
  · intro a b n h
    rw [←D_sub₁]
    exact D_first _ _ _ h
  · intro a b n h
    rw [←map_sub]
    exact deriv_bound _ _ h

theorem D_cyclic (i : J) (x : Free k J) :
    (asFormal (D i x 1)).val = dCyc (order J) i (asFormal x).val := by
  rw [cyclic];rfl

#print axioms D_cyclic
end Chain
end HigherReconstruction.PCDual.GZ.Jacobi
