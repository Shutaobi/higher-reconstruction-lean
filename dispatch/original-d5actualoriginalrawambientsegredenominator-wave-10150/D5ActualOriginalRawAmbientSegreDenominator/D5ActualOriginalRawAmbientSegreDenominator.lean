import D5ActualOriginalRawAmbientSegreBoxRead
import Mathlib.Data.Fintype.BigOperators

/-! A standard Segre chart denominator on the actual original
raw ambient is the literal original residual denominator times
the first ratio exactly when the first frame bit changes. -/
open scoped BigOperators
noncomputable section

namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalRawAmbientFiveFactor

open UniversalResidual RawProjectiveMixedSwitch HROriginalKMRawOriginalBaseOverlap
open HROriginalRawAmbientFiveFlip

universe u
variable (K : Type u) [Field K]

local instance rawSegreDenominatorRing : CommRing (FirstOriginalReciprocalRawFour K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FirstUProduct K)

theorem originalRawSegreMonomial_frame_denominator (a b : RawOriginalProjectiveFrame) :
    originalRawSegreMonomial K a (frameMarks b) =
      (if a.firstV ≠ b.firstV then ambientMarkedSlot K none else 1) *
        denominator (FirstUProduct K) (originalVFrameDiff a.residual b.residual) := by
  rw [originalRawSegreMonomial, originalRawSegreDifference, Finset.prod_filter, Fintype.prod_option]
  change ((if a.firstV ≠ b.firstV then ambientMarkedSlot K none else 1) *
    ∏ j : Fin 4, if a.residual j ≠ b.residual j then
      (MvPolynomial.X j : FirstOriginalReciprocalRawFour K) else 1) = _
  have hdiff : Finset.univ.filter (fun j : Fin 4 => a.residual j ≠ b.residual j) =
      originalVFrameDiff a.residual b.residual := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, originalVFrameDiff_mem]
  rw [← Finset.prod_filter, hdiff, denominator]

#print axioms originalRawSegreMonomial_frame_denominator

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalRawAmbientFiveFactor
end
