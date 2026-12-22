import HROriginalKMIndependentOldRawGlue
import HROriginalKMBaseChangeOpenDescent

/-! The independent old Scheme's raw charts are the full inverse
images of their corresponding ambient opens. Test schemes are
arbitrary and the local squares use the same two original legs. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMIndependentOldRawAtlas
open HROriginalKMMonoFamilyAtlas HROriginalKMOriginalRawAmbientPairAlignment HROriginalKMOriginalRawAmbientGlue
open HROriginalKMRawAllExactPullbacks HROriginalKMBaseChangeOpenDescent
universe u
variable (K : Type u) [Field K] [CharZero K]

theorem independentOldRawPair_over_ambient_chart (a b : OriginalPublishedFrameIndex) :
    IsPullback (originalPublishedRawPair_left K a.1 b.1 a.2 b.2)
      (originalPublishedRawPair_right K a.1 b.1 a.2 b.2 ≫ originalRawFrameClosureInclusion K b.1 b.2)
      (independentOldRawFrameInAmbient K a) (literalOriginalRawAmbientIncl K (independentOldRawFrame b)) := by
  have hr := (originalRawGraphPair_right_ambient_pullback K a.1 b.1 a.2 b.2).w
  rw [hr]
  exact (originalRawGraphPair_left_ambient_pullback K a.1 b.1 a.2 b.2).paste_vert
    (literalOriginalRawAmbientPairPullback K (independentOldRawFrame a) (independentOldRawFrame b))

def independentOldRawChartDescent (b : OriginalPublishedFrameIndex) :
    Data (independentOldRawAtlas K).gluedCover (independentOldRawInAmbient K)
      (literalOriginalRawAmbientIncl K (independentOldRawFrame b))
      (independentOldRawChartIncl K b) (originalRawFrameClosureInclusion K b.1 b.2) where
  square := independentOldRawChartIncl_over K b
  chart a := originalPublishedRawPair K a.down.1 b.1 a.down.2 b.2
  inc a := originalPublishedRawPair_right K a.down.1 b.1 a.down.2 b.2
  toOld a := originalPublishedRawPair_left K a.down.1 b.1 a.down.2 b.2
  restricted a := (independentOldRawSchemePair K a.down b).flip
  localPB a := by
    have hc : (independentOldRawAtlas K).gluedCover.f a ≫ independentOldRawInAmbient K =
        independentOldRawFrameInAmbient K a.down :=
      independentOldRawChartIncl_over K a.down
    rw [hc]
    exact independentOldRawPair_over_ambient_chart K a.down b

theorem independentOldRawChart_cartesian (b : OriginalPublishedFrameIndex) :
    IsPullback (independentOldRawChartIncl K b) (originalRawFrameClosureInclusion K b.1 b.2)
      (independentOldRawInAmbient K) (literalOriginalRawAmbientIncl K (independentOldRawFrame b)) :=
  global_isPullback (independentOldRawChartDescent K b)

#print axioms independentOldRawPair_over_ambient_chart
#print axioms independentOldRawChart_cartesian
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMIndependentOldRawAtlas
