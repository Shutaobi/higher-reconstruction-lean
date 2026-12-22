import HROriginalKMPublishedRawVProductCompletedClosed
import HROriginalKMOriginalCompletedRelativeChartPushout

/-! The smaller original completed V ambient projects its four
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

open HROriginalPublishedRawVProductClosedScalar HROriginalPublishedRawVProductCompletedClosed

local instance firstRawFourRing : CommRing (FirstOriginalReciprocalRawFour K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FirstUProduct K)
local instance nativeVRawAmbientRing : CommRing (ResidualAmbient K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := OldVChart K)
local instance nativeVRawGraphRing (f : Fin 4 → Bool) : CommRing (OriginalRawFrameClosureRing K true f) :=
  Ideal.Quotient.commRing (RingHom.ker (wholeRawSameSideBaseDense K true f))

theorem publishedRawVProductProjection_slot (f : Fin 4 → Bool) (j : Fin 4) :
    originalVFirstWireProduct_closedProjection K f (MvPolynomial.X j) =
      ActualGraphCut.cutRead (firstOriginalVFrameCommon_read K f) (MvPolynomial.X j : FirstOriginalReciprocalRawFour K) := by
  simpa only [firstVWholeRawFrameNormalizedMap, MvPolynomial.map_X] using
    originalVFirstWireProduct_closedProjection_read K f (MvPolynomial.X j : FirstOriginalReciprocalRawFour K)

variable (c i : K) (hi : i ^ 2 = -1)

theorem publishedRawVCompletedProjection_slot (f : Fin 4 → Bool) (j : Fin 4) :
    publishedRawVCompletedProjection K c i hi f
        (originalChartReadIntoCompletion c (publishedRawVProductScalar K) i hi (MvPolynomial.X j)) =
      originalChartReadIntoCompletion c (publishedRawFrameWireScalar K (true, f)) i hi
        (ActualGraphCut.cutRead (firstOriginalVFrameCommon_read K f) (MvPolynomial.X j : FirstOriginalReciprocalRawFour K)) :=
  (originalCompletedChartMap_reads_original c (publishedRawVProductScalar K)
    (publishedRawFrameWireScalar K (true, f)) (originalVFirstWireProduct_closedProjection K f)
    (publishedRawVProductProjection_readsWire K f) i hi (MvPolynomial.X j)).trans
      (congrArg (originalChartReadIntoCompletion c (publishedRawFrameWireScalar K (true, f)) i hi)
        (publishedRawVProductProjection_slot K f j))

#print axioms publishedRawVProductProjection_slot
#print axioms publishedRawVCompletedProjection_slot
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedCompletedAmbientCoordinates
