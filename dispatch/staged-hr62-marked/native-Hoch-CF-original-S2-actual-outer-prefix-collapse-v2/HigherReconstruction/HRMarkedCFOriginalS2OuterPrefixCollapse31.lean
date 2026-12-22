import HigherReconstruction.HRMarkedCFActualFactorRankPrefix31

/-! The true quotient degree sums each actual labelled parent block.
The survivor prefix is precisely the original outer prefix; at
an assigned inside target there is also its actual within-block
prefix, the term used by the Laurent Leibniz derivative. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open Motion.Stokes.Configuration.OrderingSign
open scoped Classical
variable {b m : ℕ} {G : Codim b m} (F : RealFace G) (L : F.Labels)

theorem cfActualListMapSumFlatMap31 {A B M : Type*} [AddMonoid M]
    (l : List A) (f : A → List B) (d : B → M) :
    ((l.flatMap f).map d).sum = (l.map (fun v => ((f v).map d).sum)).sum := by
  induction l with
  | nil => rfl
  | cons v l ih =>
    simp only [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons,ih]

def cfOriginalS2OuterBlockDegree31 (d : Vertex b m → ℤ) (v : CFOriginalS2OuterVertex31 F) : ℤ :=
  ((cfOriginalS2ExpandedVertexBlock31 F L v).map d).sum

theorem cfOriginalS2OuterBlockDegree_mark31 (d : Vertex b m → ℤ) :
    cfOriginalS2OuterBlockDegree31 F L d (.inr (cfOriginalS2MarkedGround31 F L)) =
      ((cfOriginalS2ClusterVertexOrder31 F L).map d).sum := by
  have h := (cfOriginalS2OuterVertex_none31 F L (.inr (cfOriginalS2MarkedGround31 F L))).mpr rfl
  rw [cfOriginalS2OuterBlockDegree31,cfOriginalS2ExpandedVertexBlock31,h]

theorem cfOriginalS2OuterBlockDegree_survivor31 (d : Vertex b m → ℤ) (v : CFOriginalS2OutsideVertex31 F) :
    cfOriginalS2OuterBlockDegree31 F L d ((cfOriginalS2OuterVertexEquiv31 F L).symm (some v)) = d v.val := by
  rw [cfOriginalS2OuterBlockDegree31,cfOriginalS2ExpandedVertexBlock31,Equiv.apply_symm_apply]
  simp

theorem cfOriginalS2ExpandedOuterPrefix_survivor31 (d : Vertex b m → ℤ) (v : CFOriginalS2OutsideVertex31 F) :
    cfActualRankPrefix31 (cfOriginalS2ExpandedAddress31 F L) d v.val =
      cfActualRankPrefix31 cfActualFactorRank31 (cfOriginalS2OuterBlockDegree31 F L d)
        ((cfOriginalS2OuterVertexEquiv31 F L).symm (some v)) := by
  rw [cfOriginalS2ExpandedPrefix_survivor31,cfActualFactorRankPrefix31,cfActualListMapSumFlatMap31]
  rfl

theorem cfOriginalS2ExpandedOuterPrefix_inside31 (d : Vertex b m → ℤ)
    (i : Fin (F.aerials.card+F.grounds.card)) :
    cfActualRankPrefix31 (cfOriginalS2ExpandedAddress31 F L) d ((cfOriginalS2ClusterFin31 F L) i).val =
      cfActualRankPrefix31 cfActualFactorRank31 (cfOriginalS2OuterBlockDegree31 F L d)
        (.inr (cfOriginalS2MarkedGround31 F L)) +
        (((cfOriginalS2ClusterVertexOrder31 F L).take i.val).map d).sum := by
  rw [cfOriginalS2ExpandedPrefix_inside31,cfActualFactorRankPrefix31,cfActualListMapSumFlatMap31]
  rfl

#print axioms cfActualListMapSumFlatMap31
#print axioms cfOriginalS2OuterBlockDegree_mark31
#print axioms cfOriginalS2OuterBlockDegree_survivor31
#print axioms cfOriginalS2ExpandedOuterPrefix_survivor31
#print axioms cfOriginalS2ExpandedOuterPrefix_inside31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
