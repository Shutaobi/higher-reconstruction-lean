import D5GeoKMPublishedRawVNativeProjection
import D5GeoKMRawProjectiveMixedLocalizationSwitch

/-! The literal first and the four independent residual chart marks
in the completed original closed graph projection. No localization
or reduced graph is used in these equalities. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedCompletedAmbientCoordinates
open CategoryTheory CategoryTheory.Limits
open HigherReconstruction.D5Contact.Formal.Geometry
open W4Universal UniversalResidual W4NativeSpecialization HROriginalFirstVWireSide
open HROriginalPublishedRawFrameCompletedSpec HROriginalPublishedRawVProductClosedScalar
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMOriginalArcChartCompletedRings
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMOriginalCompletedChartPushoutOverWire
universe u
variable (K : Type u) [Field K] [CharZero K]

local instance nativeProjectionVFirstRawPolynomial : CommRing (FirstOriginalReciprocalRawFour K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FirstUProduct K)
local instance nativeProjectionVFirstSmallAmbient : CommRing (ResidualAmbient K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := OldVChart K)
local instance nativeProjectionVFirstDenseRing : CommRing (OldVDenseU K) :=
  inferInstanceAs (CommRing (Localization.Away (gCoeff K (MvPolynomial.X none))))

local instance publishedRawVGraphNativeProjectionFirstRing (f : Fin 4 → Bool) : CommRing (OriginalRawFrameClosureRing K true f) :=
  Ideal.Quotient.commRing (RingHom.ker (wholeRawSameSideBaseDense K true f))

variable {K} (c : K) (i : {z : K // z ^ 2 = -1}) (f : Fin 4 → Bool)

open HROriginalPublishedRawVProductCompletedClosed

open RawProjectiveMixedSwitch

theorem publishedVCompletedAmbient_old_first :
    w4OldNative c i (actualFirstVCutEquiv K (originalVSurface_ratio K)) = coord (KMOverlap.actual c i) := by
  rw [← originalOldVNativeCompletedRead_eq_w4OldNative c i]
  exact originalOldVNativeCompletedRead_cutRatio c i

theorem publishedRawVNativeProjection_first :
    publishedRawVNativeProjection c i f (MvPolynomial.C (coord (KMOverlap.actual c i))) =
      originalChartReadIntoCompletion c (publishedRawFrameWireScalar K (true, f)) i.1 i.2
        (publishedRawVGraphNativeCoeffOld K f (actualFirstVCutEquiv K (originalVSurface_ratio K))) := by
  let a : OldVChart K := (actualFirstVCutEquiv K (originalVSurface_ratio K))
  have h := congrArg (fun g : CommRingCat.of (OldVChart K) ⟶ CommRingCat.of (secondCompletedArcTensor c (publishedRawFrameWireScalar K (true, f)) i.1 i.2) => g.hom a)
    (publishedRawVGraphNativeCoeff_old c i f)
  change (publishedRawVGraphNativeCoeff c i f).hom (w4OldNative c i a) =
    originalChartReadIntoCompletion c (publishedRawFrameWireScalar K (true, f)) i.1 i.2
      (publishedRawVGraphNativeCoeffOld K f a) at h
  exact (publishedRawVNativeProjection_coeff c i f _).trans
    ((congrArg (publishedRawVGraphNativeCoeff c i f).hom (publishedVCompletedAmbient_old_first c i).symm).trans h)

theorem publishedRawVNativeProjection_residualMark (J : Finset (Fin 4)) :
    publishedRawVNativeProjection c i f
      (denominator (KMOverlap.VChart c i) J) =
        ∏ j ∈ J, publishedRawVNativeProjectionRatio c i f j := by
  rw [denominator, map_prod]
  simp only [publishedRawVNativeProjection_slot]

#print axioms publishedVCompletedAmbient_old_first
#print axioms publishedRawVNativeProjection_first
#print axioms publishedRawVNativeProjection_residualMark
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedCompletedAmbientCoordinates
