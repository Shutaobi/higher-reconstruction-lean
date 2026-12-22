import HigherReconstruction.HRMarkedCFOriginalS2ExpandedAddress31
import HigherReconstruction.HRMarkedCFActualVertexOrderDoubleSum31

/-! The sign of expanding the actual marked vertex block uses the
rank inversion of the same original and expanded order. This is the
explicit term transported by the real parent tau. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open Motion.Stokes.Configuration.OrderingSign
open scoped Classical
variable {b m : ℕ} {G : Codim b m} (F : RealFace G) (L : F.Labels)

theorem cfOriginalS2ExpandedRank_readsInversion31 (d : Vertex b m → ℤ) :
    cfActualVertexInv31 d (vertices b m) - cfActualVertexInv31 d (cfOriginalS2ExpandedVertexOrder31 F L) =
      -cfActualRankInvBilinear31 address (cfOriginalS2ExpandedAddress31 F L) d d := by
  have hu : (cfOriginalS2ExpandedVertexOrder31 F L).toFinset = Finset.univ := by
    ext v
    simp [cfOriginalS2ExpandedVertexOrder_mem31 F L v]
  rw [cfActualRankInvBilinear_readsVertexInv31 _ address _ cfOriginalS2DefaultAddress_sorted31
      vertices_unique vertices_complete,cfActualRankInvBilinear_same31,zero_sub,
    cfActualRankInvBilinear_readsVertexInv31 _ _ _ (cfOriginalS2ExpandedAddress_sorted31 F L)
      (cfOriginalS2ExpandedVertexOrder_nodup31 F L) hu]

#print axioms cfOriginalS2ExpandedRank_readsInversion31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
