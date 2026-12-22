import HigherReconstruction.DiagonalBRTVLiteralCOSNormalizedCobarBlockDifferentialLength21
import HigherReconstruction.DiagonalBRTVLiteralCOSNormalizedCobarLengthCleanWordDifferential21
import HigherReconstruction.DiagonalBRTVLiteralCOSNormalizedCobarLengthSupportSup21

/-! The actual normalized differential preserves each level of the
original total-letter filtration. This reuses the clean-block bound
and the literal graded Leibniz induction without changing the map. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open BarVariation BarCoderivation BarMarked
variable {k : Type} [Field k] {J : ℤ → Type} (u : Sigma J) {m : Ops k (Sigma J)}

theorem normalizedCobLengthAtMost_d_stable21 (st : StrictMinimal (susp J) u m) (n : ℕ) :
    normalizedCobLengthAtMost21 k u n ≤
      (normalizedCobLengthAtMost21 k u n).comap (normalizedCobDifferential21 u st) := by
  refine normalizedCobLengthAtMost_map_of_cleanWord21 u (normalizedCobDifferential21 u st) n n ?_
  intro bs hlen
  exact (normalizedCobLengthAtMost_mono21 (k:=k) u hlen)
    (normalizedCobDifferential_lengthCleanWord21 u st
      (normalizedCobDifferential_lengthCleanBlock21 u st) bs)

#print axioms normalizedCobLengthAtMost_d_stable21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
