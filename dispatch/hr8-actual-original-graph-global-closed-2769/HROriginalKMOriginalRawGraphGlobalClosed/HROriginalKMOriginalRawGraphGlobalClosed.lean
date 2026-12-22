import HROriginalKMOriginalRawGraphAmbientCartesian
import HROriginalKMActualRawAffineGraphClosed
import HROriginalKMStalkSurjectiveOverTargetCover

/-! The actual original graph closes in the independently glued raw
ambient. Each literal chart is the full native inverse image. Thus
the global map is a topological closed embedding and is surjective
on every stalk. The proof uses the actual chart quotient and two
independent native atlas constructions. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMOriginalRawGraphGlobalClosed

open HROriginalSecondSixthGlue HROriginalKMRawOriginalCoversSix HROriginalKMRawAllExactPullbacks
open HROriginalKMOriginalRawAmbientOpenRanges HROriginalKMOriginalRawAmbientGlue
open HROriginalKMOriginalRawGraphIntoAmbient HROriginalKMOriginalRawGraphAmbientCartesian
open HROriginalKMActualRawAffineGraphClosed HROriginalKMClosedOverTargetCover
universe u
variable (K : Type u) [Field K] [CharZero K]

def literalOriginalAmbientOpenCover : Scheme.OpenCover.{0} (literalOriginalRawAmbient K) :=
  Scheme.Cover.mkOfCovers OriginalPublishedFrameIndex (fun _ => rawAmbientAffineSpec K)
    (fun a => literalOriginalRawAmbientIncl K (asOriginalRawProjectiveFrame a))
    (fun x => by
      obtain ⟨a, y, hy⟩ := literalOriginalRawAmbientCover K x
      exact ⟨(a.firstV, a.residual), y, hy⟩)
    (fun a => literalOriginalRawAmbientIncl_open K (asOriginalRawProjectiveFrame a))

def originalRawGraphClosureData :
    Data (literalOriginalAmbientOpenCover K) (originalRawGraphToGluedAmbient K) where
  localSource a := originalRawFrameClosureSpec K a.1 a.2
  intoSource a := actualRawFrameIntoSix K a.1 a.2
  intoTarget a := originalRawFrameClosureInclusion K a.1 a.2
  chart_pullback a := actualOriginalRawAmbientChart_cartesian K a

theorem originalRawGraphGlobal_closed : Topology.IsClosedEmbedding (originalRawGraphToGluedAmbient K).base :=
  (originalRawGraphClosureData K).global_closed (fun a => actualRawGraphInclusion_closed K a.1 a.2)

theorem originalRawGraphGlobal_stalk_surj (x : literalSixChartScheme K) :
    Function.Surjective ((originalRawGraphToGluedAmbient K).stalkMap x).hom :=
  (originalRawGraphClosureData K).global_stalk_surj (fun a => actualRawGraphInclusion_stalk_surj K a.1 a.2) x

#print axioms originalRawGraphClosureData
#print axioms originalRawGraphGlobal_closed
#print axioms originalRawGraphGlobal_stalk_surj

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMOriginalRawGraphGlobalClosed
