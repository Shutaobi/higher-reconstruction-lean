import HROriginalKMIndependentOldRawCartesian
import HROriginalKMOriginalRawGraphGlobalClosed

/-! Closed-immersion data for the actual independently glued old
graph, not a replacement by the literal six source. Its own 32
pullback squares and the same local quotient immersions give the
global topological and stalk assertions. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMIndependentOldRawAtlas
open HROriginalKMRawAllExactPullbacks HROriginalKMOriginalRawAmbientGlue
open HROriginalKMOriginalRawGraphIntoAmbient HROriginalKMOriginalRawGraphGlobalClosed
open HROriginalKMActualRawAffineGraphClosed HROriginalKMClosedOverTargetCover
universe u
variable (K : Type u) [Field K] [CharZero K]

def independentOldRawAmbientClosureData :
    Data (literalOriginalAmbientOpenCover K) (independentOldRawInAmbient K) where
  localSource a := originalRawFrameClosureSpec K a.1 a.2
  intoSource a := independentOldRawChartIncl K a
  intoTarget a := originalRawFrameClosureInclusion K a.1 a.2
  chart_pullback a := independentOldRawChart_cartesian K a

theorem independentOldRawAmbient_closed :
    Topology.IsClosedEmbedding (independentOldRawInAmbient K).base :=
  (independentOldRawAmbientClosureData K).global_closed
    (fun a => actualRawGraphInclusion_closed K a.1 a.2)

theorem independentOldRawAmbient_stalk_surj (x : independentOldRawScheme K) :
    Function.Surjective ((independentOldRawInAmbient K).stalkMap x).hom :=
  (independentOldRawAmbientClosureData K).global_stalk_surj
    (fun a => actualRawGraphInclusion_stalk_surj K a.1 a.2) x

#print axioms independentOldRawAmbientClosureData
#print axioms independentOldRawAmbient_closed
#print axioms independentOldRawAmbient_stalk_surj
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMIndependentOldRawAtlas
end
