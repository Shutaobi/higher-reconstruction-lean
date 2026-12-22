import HigherReconstruction.DiagonalBRTVLiteralCOSNormalizedCobarGradedCochain21
import HigherReconstruction.DiagonalBRTVLiteralCOSNormalizedCobarGradedMul21
import HigherReconstruction.DiagonalBRTVLiteralCOSNormalizedCobarIntegralParity21

/-! The actual cochain differential satisfies the native integer-graded
Leibniz rule for the original normalized quotient product. The sign is
the same quotient parity, not an assumed graded comparison. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
variable {k : Type} [Field k] {J : ℤ → Type} (u : Sigma J) {m : Ops k (Sigma J)}

private theorem twist_mulValue21 (p : ℤ) (a b : NormalizedBlockAlgebra21 k u) :
    DiagonalWeights.twist p (a*b) = DiagonalWeights.twist p a * b := by
  by_cases h : p%2 = 0
  · simp only [DiagonalWeights.twist,if_pos h]
  · simp only [DiagonalWeights.twist,if_neg h]
    exact (neg_mul a b).symm

theorem normalizedCobGradedTwist_read21 (p q : ℤ) (x : normalizedCobIntegralPiece21 k u q) :
    (DiagonalWeights.twist p x).val = DiagonalWeights.twist p x.val :=
  DiagonalWeights.twist_map (normalizedCobIntegralPiece21 k u q).subtype p x

theorem normalizedCobGradedCochain_leibniz21 (st : StrictMinimal (susp J) u m)
    {p q n : ℤ} (e : p+q=n)
    (x : normalizedCobIntegralPiece21 k u p) (y : normalizedCobIntegralPiece21 k u q) :
    (normalizedCobGradedCochain21 u st).d n (normalizedCobGradedMul21 u e x y) =
      normalizedCobGradedMul21 u (show p+1+q=n+1 by omega)
        ((normalizedCobGradedCochain21 u st).d p x) y +
      DiagonalWeights.twist p (normalizedCobGradedMul21 u (show p+(q+1)=n+1 by omega)
        x ((normalizedCobGradedCochain21 u st).d q y)) := by
  have h := normalizedCobDifferential_leibniz21 u st x.val y.val
  rw [normalizedCobParity_integralTwist21 u st p x,← twist_mulValue21 u p] at h
  apply Subtype.ext
  simpa only [Submodule.coe_add,normalizedCobGradedCochain_read21,
    normalizedCobGradedMul_read21,normalizedCobGradedTwist_read21] using h

#print axioms normalizedCobGradedTwist_read21
#print axioms normalizedCobGradedCochain_leibniz21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
