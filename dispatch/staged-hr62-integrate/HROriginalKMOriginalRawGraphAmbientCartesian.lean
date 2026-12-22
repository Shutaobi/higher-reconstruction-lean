import HROriginalKMOriginalRawGraphIntoAmbient
import HROriginalKMBaseChangeOpenDescent

/-! Each literal original affine graph cut is the full inverse image
of its actual ambient chart under the genuine global graph map.
Its proof is Scheme descent against arbitrary test schemes: the
two native pair intersections already verified separately are
what fill the local pullback squares. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMOriginalRawGraphAmbientCartesian

open HROriginalSecondSixthGlue HROriginalKMRawOriginalCoversSix HROriginalKMRawAllExactPullbacks
open HROriginalKMOriginalRawAmbientGlue HROriginalKMOriginalRawGraphIntoAmbient
open HROriginalKMBaseChangeOpenDescent
universe u
variable (K : Type u) [Field K] [CharZero K]

def actualOriginalRawAmbientChartDescent (b : OriginalPublishedFrameIndex) :
    Data (actualRawFramesCoverSix K) (originalRawGraphToGluedAmbient K)
      (literalOriginalRawAmbientIncl K (asOriginalRawProjectiveFrame b))
      (actualRawFrameIntoSix K b.1 b.2) (originalRawFrameClosureInclusion K b.1 b.2) where
  square := originalRawGraphToGluedAmbient_reads K b
  chart a := originalPublishedRawPair K a.1 b.1 a.2 b.2
  inc a := originalPublishedRawPair_right K a.1 b.1 a.2 b.2
  toOld a := originalPublishedRawPair_left K a.1 b.1 a.2 b.2
  restricted a := (originalPublishedRawPair_isPullback K a.1 b.1 a.2 b.2).flip
  localPB a := originalRawGraphToGluedAmbient_pair_cartesian K a b

theorem actualOriginalRawAmbientChart_cartesian (b : OriginalPublishedFrameIndex) :
    IsPullback (actualRawFrameIntoSix K b.1 b.2) (originalRawFrameClosureInclusion K b.1 b.2)
      (originalRawGraphToGluedAmbient K) (literalOriginalRawAmbientIncl K (asOriginalRawProjectiveFrame b)) :=
  global_isPullback (actualOriginalRawAmbientChartDescent K b)

#print axioms actualOriginalRawAmbientChartDescent
#print axioms actualOriginalRawAmbientChart_cartesian

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMOriginalRawGraphAmbientCartesian
