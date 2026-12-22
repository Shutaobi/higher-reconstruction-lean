import HigherReconstruction.DiagonalBRTVLiteralCOSNormalizedCobarDirectSumGrading21
import Mathlib.RingTheory.GradedAlgebra.Basic

/-! The inverse of the clean coefficient decomposition is exactly
the sum of the original submodule inclusions. Thus the genuine
normalized quotient is internally integer graded as an algebra. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open scoped DirectSum
variable {k : Type} [Field k] {J : ℤ → Type}

theorem normalizedCobDirectSumEquiv_symm_sum21 (u : Sigma J) :
    (normalizedCobDirectSumEquiv21 k u).symm.toLinearMap =
      DirectSum.coeLinearMap (normalizedCobIntegralPiece21 k u) := by
  apply DirectSum.linearMap_ext
  intro n
  apply LinearMap.ext
  intro x
  let A : ℤ → Submodule k (NormalizedBlockAlgebra21 k u) := normalizedCobIntegralPiece21 k u
  change (normalizedCobDirectSumEquiv21 k u).symm (DirectSum.of (fun i => ↥(A i)) n x) =
    DirectSum.coeLinearMap A (DirectSum.of (fun i => ↥(A i)) n x)
  calc
    _ = (normalizedCobDirectSumEquiv21 k u).symm (normalizedCobDirectSumEquiv21 k u x.val) :=
      congrArg (fun y : (⨁ i : ℤ, ↥(A i)) => (normalizedCobDirectSumEquiv21 k u).symm y)
        (normalizedCobDirectSumEquiv_onPiece21 u n x).symm
    _ = x.val := (normalizedCobDirectSumEquiv21 k u).symm_apply_apply x.val
    _ = _ := (DirectSum.coeLinearMap_of A n x).symm

theorem normalizedCobIntegralPiece_isInternal21 (u : Sigma J) :
    DirectSum.IsInternal (normalizedCobIntegralPiece21 k u) := by
  have h : Function.Bijective (DirectSum.coeLinearMap (normalizedCobIntegralPiece21 k u)) := by
    rw [← normalizedCobDirectSumEquiv_symm_sum21 u]
    exact (normalizedCobDirectSumEquiv21 k u).symm.bijective
  exact h

def normalizedCobIntegralGradedMonoid21 (k : Type) [Field k] (u : Sigma J) :
    SetLike.GradedMonoid (normalizedCobIntegralPiece21 k u) where
  one_mem := normalizedCobIntegralPiece_one21 u
  mul_mem _ _ _ _ hx hy := normalizedCobIntegralPiece_mul21 u hx hy

def normalizedCobIntegralGradedAlgebra21 (k : Type) [Field k] (u : Sigma J) :
    GradedAlgebra (normalizedCobIntegralPiece21 k u) := by
  letI : SetLike.GradedMonoid (normalizedCobIntegralPiece21 k u) :=
    normalizedCobIntegralGradedMonoid21 k u
  exact (normalizedCobIntegralPiece_isInternal21 (k:=k) u).gradedAlgebra

#print axioms normalizedCobDirectSumEquiv_symm_sum21
#print axioms normalizedCobIntegralPiece_isInternal21
#print axioms normalizedCobIntegralGradedAlgebra21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
