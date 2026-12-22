import HigherReconstruction.HRMarkedCFActualRankPrefixListSplit31
import HigherReconstruction.HRMarkedCFOriginalS2ExpandedAddress31

/-! Expand an actual prefix in the recognised original block order:
the surviving outside vertex sees all earlier blocks; an inside
vertex sees those same blocks and its *own* actual inner prefix. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open Motion.Stokes.Configuration.OrderingSign
open scoped Classical
variable {b m : ℕ} {G : Codim b m} (F : RealFace G) (L : F.Labels)
set_option maxHeartbeats 1450000

abbrev cfOriginalS2OuterVertexOrder31 : List (CFOriginalS2OuterVertex31 F) :=
  cfActualFactorVertices31 (b+1-F.aerials.card) (m-F.grounds.card+1)

theorem cfOriginalS2ExpandedPrefix_split31 (d : Vertex b m → ℤ) (p q : List (Vertex b m))
    (v : Vertex b m) (he : cfOriginalS2ExpandedVertexOrder31 F L = p++v::q) :
    cfActualRankPrefix31 (cfOriginalS2ExpandedAddress31 F L) d v = (p.map d).sum := by
  have hu : (cfOriginalS2ExpandedVertexOrder31 F L).toFinset = Finset.univ := by
    ext a
    simp [cfOriginalS2ExpandedVertexOrder_mem31 F L a]
  exact cfActualRankPrefix_of_split31 _ d p q v
    (he ▸ cfOriginalS2ExpandedAddress_sorted31 F L)
    (he ▸ cfOriginalS2ExpandedVertexOrder_nodup31 F L) (he ▸ hu)

theorem cfOriginalS2ExpandedPrefix_insideSplit31 (d : Vertex b m → ℤ)
    (p q : List (CFOriginalS2OuterVertex31 F)) (u z : List (Vertex b m)) (v : Vertex b m)
    (hO : cfOriginalS2OuterVertexOrder31 F =
      p++(.inr (cfOriginalS2MarkedGround31 F L) : CFOriginalS2OuterVertex31 F)::q)
    (hI : cfOriginalS2ClusterVertexOrder31 F L = u++v::z) :
    cfActualRankPrefix31 (cfOriginalS2ExpandedAddress31 F L) d v =
      (((p.flatMap (cfOriginalS2ExpandedVertexBlock31 F L)).map d).sum) + (u.map d).sum := by
  let B := cfOriginalS2ExpandedVertexBlock31 F L
  let t : CFOriginalS2OuterVertex31 F := .inr (cfOriginalS2MarkedGround31 F L)
  have Ht : B t = cfOriginalS2ClusterVertexOrder31 F L := by
    change cfOriginalS2ExpandedVertexBlock31 F L t = _
    rw [cfOriginalS2ExpandedVertexBlock31,(cfOriginalS2OuterVertex_none31 F L t).mpr rfl]
  have he : cfOriginalS2ExpandedVertexOrder31 F L = (p.flatMap B++u)++v::(z++q.flatMap B) := by
    change (cfOriginalS2OuterVertexOrder31 F).flatMap B = _
    rw [hO,List.flatMap_append,List.flatMap_cons,Ht,hI]
    simp only [List.append_assoc,List.cons_append]
  rw [cfOriginalS2ExpandedPrefix_split31 F L d _ _ v he,List.map_append,List.sum_append]

theorem cfOriginalS2ExpandedPrefix_survivorSplit31 (d : Vertex b m → ℤ)
    (p q : List (CFOriginalS2OuterVertex31 F)) (v : CFOriginalS2OutsideVertex31 F)
    (hO : cfOriginalS2OuterVertexOrder31 F =
      p++(cfOriginalS2OuterVertexEquiv31 F L).symm (some v)::q) :
    cfActualRankPrefix31 (cfOriginalS2ExpandedAddress31 F L) d v.val =
      (((p.flatMap (cfOriginalS2ExpandedVertexBlock31 F L)).map d).sum) := by
  let B := cfOriginalS2ExpandedVertexBlock31 F L
  let E := cfOriginalS2OuterVertexEquiv31 F L
  have Hv : B (E.symm (some v)) = [v.val] := by
    change cfOriginalS2ExpandedVertexBlock31 F L (E.symm (some v)) = _
    rw [cfOriginalS2ExpandedVertexBlock31,E.apply_symm_apply]
  have he : cfOriginalS2ExpandedVertexOrder31 F L = p.flatMap B++v.val::q.flatMap B := by
    change (cfOriginalS2OuterVertexOrder31 F).flatMap B = _
    rw [hO,List.flatMap_append,List.flatMap_cons,Hv]
    rfl
  exact cfOriginalS2ExpandedPrefix_split31 F L d _ _ v.val he

#print axioms cfOriginalS2ExpandedPrefix_split31
#print axioms cfOriginalS2ExpandedPrefix_insideSplit31
#print axioms cfOriginalS2ExpandedPrefix_survivorSplit31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
