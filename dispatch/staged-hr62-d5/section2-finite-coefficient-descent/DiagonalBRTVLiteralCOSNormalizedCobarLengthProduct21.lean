import HigherReconstruction.DiagonalBRTVLiteralCOSNormalizedCobarLengthMapOfCleanWord21
import HigherReconstruction.DiagonalBRTVLiteralCOSNormalizedCobarLengthMonomialProduct21

/-! The original total-letter filtration is multiplicative for two
arbitrary finite clean-coordinate elements, not only when one is a
word. The two finite-support reductions keep the product order. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
variable {k : Type} [Field k] {J : ℤ → Type} (u : Sigma J)

theorem normalizedCobLengthAtMost_mul21 {n m : ℕ} {x y : NormalizedBlockAlgebra21 k u}
    (hx : x ∈ normalizedCobLengthAtMost21 k u n)
    (hy : y ∈ normalizedCobLengthAtMost21 k u m) :
    x*y ∈ normalizedCobLengthAtMost21 k u (n+m) := by
  have hL := normalizedCobLengthAtMost_map_of_cleanWord21 u (LinearMap.mulRight k y) n (n+m)
    (fun xs hx' => by
      have hR := normalizedCobLengthAtMost_map_of_cleanWord21 u
        (LinearMap.mulLeft k (normalizedCobCleanWord21 k u xs)) m (n+m)
        (fun ys hy' => normalizedCobLengthAtMost_cleanMul21 u xs ys hx' hy')
      exact hR hy)
  exact hL hx

#print axioms normalizedCobLengthAtMost_mul21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
