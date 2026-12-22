import D5GeoKMPublishedRawUNativeProjection
import D5GeoKMRawProjectiveMixedLocalizationSwitch

/-! The literal first and the four independent residual chart marks
in the completed original closed graph projection. No localization
or reduced graph is used in these equalities. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedCompletedAmbientCoordinates
open CategoryTheory CategoryTheory.Limits
open HigherReconstruction.D5Contact.Formal.Geometry
open W4Universal UniversalResidual W4NativeSpecialization HROriginalFirstUWireSide HROriginalFirstVWireSide WireSideBaseChange
open HROriginalPublishedRawFrameCompletedSpec HROriginalPublishedRawUProductClosedScalar
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMOriginalArcChartCompletedRings
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMOriginalCompletedChartPushoutOverWire
universe u
variable (K : Type u) [Field K] [CharZero K]

local instance nativeProjectionUFirstRawPolynomial : CommRing (FirstOriginalReciprocalRawFour K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FirstUProduct K)
local instance nativeProjectionUFirstSmallAmbient : CommRing (OriginalWholeUNormalizedAmbient K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := OldUChart K)
local instance nativeProjectionUFirstDenseRing : CommRing (OldVDenseU K) :=
  inferInstanceAs (CommRing (Localization.Away (gCoeff K (MvPolynomial.X none))))

local instance publishedRawUGraphNativeProjectionFirstRing (f : Fin 4 → Bool) : CommRing (OriginalRawFrameClosureRing K false f) :=
  Ideal.Quotient.commRing (RingHom.ker (wholeRawSameSideBaseDense K false f))

variable {K} (c : K) (i : {z : K // z ^ 2 = -1}) (f : Fin 4 → Bool)

open HROriginalPublishedRawUProductCompletedClosed

open RawProjectiveMixedSwitch

theorem publishedUCompletedAmbient_old_first :
    originalOldUCompletedRead c i (actualFirstUCutEquiv K (originalUSurface_ratio K)) = coord ((KMOverlap.actual c i).rev) := by
  change originalUCompletedFromSide c i
      (originalUWirePresentation K ((actualFirstUCutEquiv K).symm
        (actualFirstUCutEquiv K (originalUSurface_ratio K)))) = _
  rw [RingEquiv.symm_apply_apply, originalUWirePresentation_ratio, originalUCompletedFromSide_X]

theorem publishedRawUNativeProjection_first :
    publishedRawUNativeProjection c i f (MvPolynomial.C (coord ((KMOverlap.actual c i).rev))) =
      originalChartReadIntoCompletion c (publishedRawFrameWireScalar K (false, f)) i.1 i.2
        (publishedRawUGraphNativeCoeffOld K f (actualFirstUCutEquiv K (originalUSurface_ratio K))) := by
  let a : OldUChart K := (actualFirstUCutEquiv K (originalUSurface_ratio K))
  have h := congrArg (fun g : CommRingCat.of (OldUChart K) ⟶ CommRingCat.of (secondCompletedArcTensor c (publishedRawFrameWireScalar K (false, f)) i.1 i.2) => g.hom a)
    (publishedRawUGraphNativeCoeff_old c i f)
  change (publishedRawUGraphNativeCoeff c i f).hom (originalOldUCompletedRead c i a) =
    originalChartReadIntoCompletion c (publishedRawFrameWireScalar K (false, f)) i.1 i.2
      (publishedRawUGraphNativeCoeffOld K f a) at h
  exact (publishedRawUNativeProjection_coeff c i f _).trans
    ((congrArg (publishedRawUGraphNativeCoeff c i f).hom (publishedUCompletedAmbient_old_first c i).symm).trans h)

private theorem nativeUProjection_marked_map_prod {A B : Type u} [CommRing A] [CommRing B]
    (g : A →+* B) (J : Finset (Fin 4)) (x : Fin 4 → A) (y : Fin 4 → B)
    (h : ∀ j, g (x j) = y j) : g (∏ j ∈ J, x j) = ∏ j ∈ J, y j := by
  rw [map_prod]
  exact Finset.prod_congr rfl (fun j _ => h j)

theorem publishedRawUNativeProjection_residualMark (J : Finset (Fin 4)) :
    publishedRawUNativeProjection c i f
      (denominator (ActualUCompletedChart c i) J) =
        ∏ j ∈ J, publishedRawUNativeProjectionRatio c i f j := by
  change publishedRawUNativeProjection c i f
    (∏ j ∈ J, (MvPolynomial.X j : PublishedUCompletedAmbient c i)) = _
  exact nativeUProjection_marked_map_prod (publishedRawUNativeProjection c i f) J
    (fun j => (MvPolynomial.X j : PublishedUCompletedAmbient c i))
    (publishedRawUNativeProjectionRatio c i f) (publishedRawUNativeProjection_slot c i f)

#print axioms publishedUCompletedAmbient_old_first
#print axioms publishedRawUNativeProjection_first
#print axioms publishedRawUNativeProjection_residualMark
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedCompletedAmbientCoordinates
