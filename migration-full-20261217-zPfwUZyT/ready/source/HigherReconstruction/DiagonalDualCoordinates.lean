import HigherReconstruction.KoszulHessian
import Mathlib.Algebra.BigOperators.Pi

namespace HigherReconstruction.CompletedMixedCoordinates
open KoszulHessian

noncomputable section

section Dual

variable {R I : Type*} [CommRing R] [Fintype I] [DecidableEq I]

/-- Coordinates of the linear dual, not a dual-dimension premise. -/
def dualCoordinates : Module.Dual R (Option I → R) ≃ₗ[R] (Option I → R) where
  toFun f i := f (Pi.single i 1)
  invFun w := row w
  left_inv f := by
    apply LinearMap.ext
    intro x
    change row (fun i ↦ f (Pi.single i 1)) x = f x
    rw [row_apply]
    conv_rhs => rw [pi_eq_sum_univ' x, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [map_smul, smul_eq_mul, mul_comm]
  right_inv w := funext (row_basis w)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [DecidableEq I] in
/-- Linear functionals on the two actual coordinate blocks expand
using the coordinate projections; the calculation does not unfold
the concrete coefficient ring. -/
theorem pair_functional_apply
    (L : Module.Dual R ((Option I → R) × Module.Dual R (Option I → R)))
    (x z : Option I → R) :
    L (x, row z) = L (x, 0) + row (fun i ↦ L (0, LinearMap.proj i)) z := by
  have h : (x, row z) = ((x, 0) + (0, row z) :
      (Option I → R) × Module.Dual R (Option I → R)) := by simp
  conv_lhs => rw [h, map_add]
  congr 1
  rw [row_apply]
  change L ((LinearMap.inr R (Option I → R) (Module.Dual R (Option I → R))) (row z)) = _
  rw [row, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  change L (0, z i • LinearMap.proj i) = L (0, LinearMap.proj i) * z i
  have hp : (0, z i • LinearMap.proj i) =
      z i • ((0, LinearMap.proj i) : (Option I → R) × Module.Dual R (Option I → R)) := by
    rw [Prod.smul_mk, smul_zero]
  rw [hp, map_smul, smul_eq_mul, mul_comm]

end Dual

#print axioms dualCoordinates
#print axioms pair_functional_apply

end
end HigherReconstruction.CompletedMixedCoordinates
