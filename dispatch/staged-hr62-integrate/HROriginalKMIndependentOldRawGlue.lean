import HROriginalKMIndependentOldRawPair
import HROriginalKMMonoFamilyAtlasGlued

/-! An independent old original graph scheme: its definitions use
only the literal old affine quotients, both original overlap legs,
and their pullbacks over the independent raw projective ambient.
They do not refer to the named six-chart scheme or its cover. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMIndependentOldRawAtlas
open HROriginalKMMonoFamilyAtlas HROriginalKMRawAllExactPullbacks HROriginalKMOriginalRawAmbientGlue
open HROriginalKMRawNativeSamePair HROriginalKMRawNativeMixedPair UniversalResidual
universe u
variable (K : Type u) [Field K] [CharZero K]

theorem independentOldRawPair_left_open (a b : OriginalPublishedFrameIndex) :
    IsOpenImmersion (originalPublishedRawPair_left K a.1 b.1 a.2 b.2) := by
  rcases a with ⟨s, f⟩
  rcases b with ⟨t, g⟩
  cases s <;> cases t
  · exact rawSamePairLeft_open K false f (originalVFrameDiff f g)
  · exact rawMixedPairLeft_open K false f (originalVFrameDiff f g)
  · exact rawMixedPairLeft_open K true f (originalVFrameDiff f g)
  · exact rawSamePairLeft_open K true f (originalVFrameDiff f g)

def independentOldRawAtlas : MonoFamilyAtlas (ULift.{u} OriginalPublishedFrameIndex) (literalOriginalRawAmbient K) where
  U a := originalRawFrameClosureSpec K a.down.1 a.down.2
  leg a := independentOldRawFrameInAmbient K a.down
  leg_mono a := independentOldRawFrameInAmbient_mono K a.down
  V a b := originalPublishedRawPair K a.down.1 b.down.1 a.down.2 b.down.2
  left a b := originalPublishedRawPair_left K a.down.1 b.down.1 a.down.2 b.down.2
  right a b := originalPublishedRawPair_right K a.down.1 b.down.1 a.down.2 b.down.2
  pair a b := independentOldRawPair_over_ambient K a.down b.down
  left_open a b := independentOldRawPair_left_open K a.down b.down

abbrev independentOldRawScheme : Scheme.{u} := (independentOldRawAtlas K).glued

def independentOldRawInAmbient : independentOldRawScheme K ⟶ literalOriginalRawAmbient K :=
  (independentOldRawAtlas K).gluedToAmbient

def independentOldRawChartIncl (a : OriginalPublishedFrameIndex) :
    originalRawFrameClosureSpec K a.1 a.2 ⟶ independentOldRawScheme K :=
  (independentOldRawAtlas K).gluedIncl ⟨a⟩

theorem independentOldRawChartIncl_over (a : OriginalPublishedFrameIndex) :
    independentOldRawChartIncl K a ≫ independentOldRawInAmbient K = independentOldRawFrameInAmbient K a :=
  (independentOldRawAtlas K).gluedToAmbient_reads ⟨a⟩

theorem independentOldRawSchemePair (a b : OriginalPublishedFrameIndex) :
    IsPullback (originalPublishedRawPair_left K a.1 b.1 a.2 b.2)
      (originalPublishedRawPair_right K a.1 b.1 a.2 b.2)
      (independentOldRawChartIncl K a) (independentOldRawChartIncl K b) :=
  (independentOldRawAtlas K).gluedPair ⟨a⟩ ⟨b⟩

#print axioms independentOldRawAtlas
#print axioms independentOldRawChartIncl_over
#print axioms independentOldRawSchemePair
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMIndependentOldRawAtlas
