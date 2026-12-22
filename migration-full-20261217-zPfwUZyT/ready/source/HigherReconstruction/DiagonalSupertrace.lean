import HigherReconstruction.DiagonalScalarMatrix

/-!
# The signed trace on the free exterior module

The cyclic identity works on ALL elements (not just homogeneous ones).
This keeps the chain and bimodule comparisons valid on the underlying
module Y without requiring extensionality by homogeneous maps.
-/
namespace HigherReconstruction.DiagonalOrdinary
noncomputable section
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar
open scoped Classical
universe u v
variable {k : Type u} {I : Type v} [Field k] [Fintype I]
section
variable {R T : Type*} [CommRing R] [CommRing T]

theorem coeffs_mul (f g : E R I) (i j : Leg I) :
    coeffs (f*g) i j = ∑ a, coeffs f i a * coeffs g a j := by
  unfold coeffs
  rw [← LinearMap.toMatrix_apply,LinearMap.toMatrix_mul,Matrix.mul_apply]
  simp only [LinearMap.toMatrix_apply]

theorem coeffs_parity (f : E R I) (i j : Leg I) :
    coeffs (parity f) i j = twist (len I i) (twist (len I j) (coeffs f i j)) := by
  let b := exteriorPiBasis R I
  have h : ∀ j, grading (b j) = twist (len I j) (b j) := grading_pi_basis _ _
  change b.repr (grading (f (grading (b j)))) i = _
  rw [grading_coord b (len I) grading h,h,twist_map,twist_coordinate]

theorem change_parity (φ : R →+* T) (f : E R I) :
    changeRing I φ (parity f) = parity (changeRing I φ f) := by
  apply coeffs_ext
  intro i j
  rw [change_coeffs,coeffs_parity,twist_map,twist_map,coeffs_parity,change_coeffs]

def str (R I : Type*) [CommRing R] [Fintype I] : E R I →ₗ[R] R where
  toFun x := ∑ i, twist (len I i) (coeffs x i i)
  map_add' x y := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    unfold coeffs twist
    split <;> simp [LinearMap.add_apply,add_comm]
  map_smul' a x := by
    change _ = a • (∑ i, twist (len I i) (coeffs x i i))
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [coeffs_smul,smul_eq_mul]
    unfold twist
    split <;> simp

theorem str_mul (x y : E R I) :
    str R I (x*y) = ∑ i, ∑ j, twist (len I i) (coeffs x i j * coeffs y j i) := by
  change (∑ i, twist (len I i) (coeffs (x*y) i i)) = _
  apply Finset.sum_congr rfl
  intro i _
  rw [coeffs_mul]
  unfold twist
  split <;> simp_all only [Finset.sum_neg_distrib]

theorem str_cyclic (x y : E R I) : str R I (x*y) = str R I (y*parity x) := by
  rw [str_mul,str_mul,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [coeffs_parity]
  unfold twist
  by_cases hi : len I i % 2 = 0 <;> by_cases hj : len I j % 2 = 0 <;>
    simp [hi,hj,mul_comm]

theorem str_cyclic' (x y : E R I) : str R I (x*y) = str R I (parity y*x) := by
  rw [str_cyclic (parity y) x,parity_twice]
end

theorem str_wt {n : ℤ} {x : ordinary k I} (h : wt n x) : Mono n (str _ _ x) := by
  apply Mono.sum
  intro i
  have hi := h i i
  rw [add_sub_cancel_right] at hi
  unfold twist
  split
  · exact hi
  · exact hi.neg

#print axioms change_parity
#print axioms str_cyclic
#print axioms str_wt
end
end HigherReconstruction.DiagonalOrdinary
