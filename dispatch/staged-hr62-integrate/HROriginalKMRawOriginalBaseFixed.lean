import HROriginalKMWireBase
import D5GeoKMUniversalRawFirstProjectiveReciprocal

/-! Before taking any graph or wire kernel, the actual first
projective reciprocal fixes the whole original polynomial
contraction base, not the chart-dependent U/V coordinate. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMRawOriginalBaseFixed
open HROriginalWireBase
universe u
variable (K : Type u) [Field K]

local instance rawOriginalBaseFirstLocalizedRing : CommRing (FirstRawProjectiveReciprocal K) :=
  inferInstanceAs (CommRing (Localization.Away (firstFullWireRatio K)))

def originalRawBaseReciprocalRead : Raw K →+* FirstRawProjectiveReciprocal K :=
  (firstRawProjectiveRead K).comp (rawInAmbient K)

private def rawBaseCoefficientRead : Coeff K →+* FirstRawProjectiveReciprocal K :=
  (firstRawProjectiveRead K).comp (MvPolynomial.C.comp (coeffInAmbient K))

private theorem rawBaseCoefficientRead_fixed :
    (firstRawProjectiveFlip K).comp (rawBaseCoefficientRead K) = rawBaseCoefficientRead K := by
  apply MvPolynomial.ringHom_ext
  · intro a
    have ha : coeffInAmbient K (MvPolynomial.C a) = MvPolynomial.C a := MvPolynomial.eval₂Hom_C _ _ _
    change firstRawProjectiveFlip K (firstRawProjectiveRead K
      (MvPolynomial.C (coeffInAmbient K (MvPolynomial.C a)))) =
      firstRawProjectiveRead K (MvPolynomial.C (coeffInAmbient K (MvPolynomial.C a)))
    rw [ha]
    exact firstRawProjectiveFlip_scalar K a
  · intro j
    cases j with
    | none =>
      have hz : coeffInAmbient K (z K) = oldUZ K := MvPolynomial.eval₂Hom_X' _ _ _
      change firstRawProjectiveFlip K (firstRawProjectiveRead K (MvPolynomial.C (coeffInAmbient K (z K)))) =
        firstRawProjectiveRead K (MvPolynomial.C (coeffInAmbient K (z K)))
      rw [hz]
      exact firstRawProjectiveFlip_Z K
    | some j =>
      have hr : coeffInAmbient K (root K j) = oldURoot K j := MvPolynomial.eval₂Hom_X' _ _ _
      change firstRawProjectiveFlip K (firstRawProjectiveRead K (MvPolynomial.C (coeffInAmbient K (root K j)))) =
        firstRawProjectiveRead K (MvPolynomial.C (coeffInAmbient K (root K j)))
      rw [hr]
      exact firstRawProjectiveFlip_root K j

theorem originalRawBaseReciprocalRead_fixed :
    (firstRawProjectiveFlip K).comp (originalRawBaseReciprocalRead K) = originalRawBaseReciprocalRead K := by
  apply MvPolynomial.ringHom_ext
  · intro a
    change firstRawProjectiveFlip K (firstRawProjectiveRead K (rawInAmbient K (MvPolynomial.C a))) =
      firstRawProjectiveRead K (rawInAmbient K (MvPolynomial.C a))
    simp only [rawInAmbient, MvPolynomial.map_C]
    exact DFunLike.congr_fun (rawBaseCoefficientRead_fixed K) a
  · intro j
    change firstRawProjectiveFlip K (firstRawProjectiveRead K (rawInAmbient K (MvPolynomial.X j))) =
      firstRawProjectiveRead K (rawInAmbient K (MvPolynomial.X j))
    simp only [rawInAmbient, MvPolynomial.map_X]
    exact firstRawProjectiveFlip_XY K j

#print axioms originalRawBaseReciprocalRead_fixed
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMRawOriginalBaseFixed
