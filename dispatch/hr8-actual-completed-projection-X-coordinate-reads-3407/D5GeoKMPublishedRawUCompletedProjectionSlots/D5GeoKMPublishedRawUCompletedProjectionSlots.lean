import HROriginalKMPublishedRawUProductCompletedClosed
import HROriginalKMOriginalCompletedRelativeChartPushout

/-! The smaller original completed U ambient projects its four
actual independent affine coordinates to the literal original raw
graph. This does not require the polynomial ambient comparison. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedCompletedAmbientCoordinates
open W4Universal UniversalResidual HROriginalPublishedRawFrameCompletedSpec
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMOriginalArcChartCompletedRings
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMOriginalCompletedChartPushoutOverWire
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMOriginalCompletedRelativeChartPushout
universe u
variable (K : Type u) [Field K] [CharZero K]

open HROriginalPublishedRawUProductClosedScalar HROriginalPublishedRawUProductCompletedClosed

local instance firstRawFourRing : CommRing (FirstOriginalReciprocalRawFour K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FirstUProduct K)
local instance nativeURawAmbientRing : CommRing (OriginalWholeUNormalizedAmbient K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := OldUChart K)
local instance nativeURawGraphRing (f : Fin 4 → Bool) : CommRing (OriginalRawFrameClosureRing K false f) :=
  Ideal.Quotient.commRing (RingHom.ker (wholeRawSameSideBaseDense K false f))

theorem publishedRawUProductProjection_slot (f : Fin 4 → Bool) (j : Fin 4) :
    originalUFirstWireProduct_closedProjection K f (MvPolynomial.X j) =
      ActualGraphCut.cutRead (firstOriginalUFrameCommon_read K f) (MvPolynomial.X j : FirstOriginalReciprocalRawFour K) := by
  simpa only [originalWholeUNormalizedMap, MvPolynomial.map_X] using
    originalUFirstWireProduct_closedProjection_read K f (MvPolynomial.X j : FirstOriginalReciprocalRawFour K)

variable (c i : K) (hi : i ^ 2 = -1)

theorem publishedRawUCompletedProjection_slot (f : Fin 4 → Bool) (j : Fin 4) :
    publishedRawUCompletedProjection K c i hi f
        (originalChartReadIntoCompletion c (publishedRawUProductScalar K) i hi (MvPolynomial.X j)) =
      originalChartReadIntoCompletion c (publishedRawFrameWireScalar K (false, f)) i hi
        (ActualGraphCut.cutRead (firstOriginalUFrameCommon_read K f) (MvPolynomial.X j : FirstOriginalReciprocalRawFour K)) :=
  (originalCompletedChartMap_reads_original c (publishedRawUProductScalar K)
    (publishedRawFrameWireScalar K (false, f)) (originalUFirstWireProduct_closedProjection K f)
    (publishedRawUProductProjection_readsWire K f) i hi (MvPolynomial.X j)).trans
      (congrArg (originalChartReadIntoCompletion c (publishedRawFrameWireScalar K (false, f)) i hi)
        (publishedRawUProductProjection_slot K f j))

#print axioms publishedRawUProductProjection_slot
#print axioms publishedRawUCompletedProjection_slot
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedCompletedAmbientCoordinates
