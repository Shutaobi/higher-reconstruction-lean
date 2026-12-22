import HigherReconstruction.GWPure
import HigherReconstruction.GWCore
import HigherReconstruction.GWRecognition

/-!
# The weighted-homogeneous specialization, using only the jet input for the Moser step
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

namespace Weights
open Chain
variable {w : J → ℕ}

theorem pure_jacobian {P : Series k J} {m : ℕ} (hp : Valid P) (h : Pure w P m) :
    Homogeneous w (jac (order J) P) := by
  suffices hle : jac (order J) P ≤ invariant w (jac (order J) P) from fun _ hQ => (hle hQ).2
  apply jac_le (invariant_closed w (jac_closed (order J) P))
  intro i
  refine ⟨dCyc_graded i hp,?_⟩
  intro d
  by_cases he : d+w i=m
  · rw [pure_same h _ _ he]
    exact jac_contains hp i
  · rw [pure_partial h _ _ he]
    exact Submodule.zero_mem _

variable [Fintype J] {K : Type u} [Fintype K] [CharZero k]

theorem weighted_recognition {W : Series k K} {V : Series k J}
    (h : Normal (bouquet K) W) (g : Normal (bouquet J) V)
    (φ : JacRing W ≃ₐ[k] JacRing V) (hw : ∀ a, 0 < w a)
    {m : ℕ} (ht : Pure w V m) (criterion : JetCriterion k J) :
    Right (potential h) (potential g) :=
  quotient_recognition h g φ hw (pure_jacobian (graded _ _ g) ht) criterion

#print axioms pure_jacobian
#print axioms weighted_recognition
end Weights
end HigherReconstruction.PCDual.GZ.Jacobi
