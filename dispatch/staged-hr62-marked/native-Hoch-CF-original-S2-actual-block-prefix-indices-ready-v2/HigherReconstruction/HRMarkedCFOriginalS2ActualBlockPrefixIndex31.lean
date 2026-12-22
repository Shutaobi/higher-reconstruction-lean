import HigherReconstruction.HRMarkedCFOriginalS2ExpandedBlockPrefix31

/-! Substitute the literal factor and cluster indices in the
verified expanded prefix split. No arbitrary List order or target
map is required to read the original prefixes. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open Motion.Stokes.Configuration.OrderingSign
open scoped Classical
variable {b m : ℕ} {G : Codim b m} (F : RealFace G) (L : F.Labels)

theorem cfActualFactorVertices_split31 {a n : ℕ} (v : Fin a ⊕ Fin n) :
    let l := cfActualFactorVertices31 a n
    let i := (finSumFinEquiv (m:=a) (n:=n) v).val
    l = l.take i ++ v :: l.drop (i+1) := by
  dsimp only
  rw [cfActualFactorVertices_index31]
  let E := finSumFinEquiv (m:=a) (n:=n)
  let l := List.ofFn E.symm
  let j : Fin l.length := ⟨(E v).val,by rw [List.length_ofFn]; exact (E v).isLt⟩
  have hj : l.get j = v := by
    change (List.ofFn E.symm).get j = v
    rw [List.get_eq_getElem,List.getElem_ofFn]
    exact E.symm_apply_apply v
  exact (cfActualListPrefix_split31 l j).trans (by rw [hj])

theorem cfOriginalS2ClusterOrder_split31 (i : Fin (F.aerials.card+F.grounds.card)) :
    let l := cfOriginalS2ClusterVertexOrder31 F L
    l = l.take i.val ++ ((cfOriginalS2ClusterFin31 F L) i).val :: l.drop (i.val+1) := by
  dsimp only
  let l := cfOriginalS2ClusterVertexOrder31 F L
  let j : Fin l.length := ⟨i.val,by
    change i.val < (List.ofFn (fun a => ((cfOriginalS2ClusterFin31 F L) a).val)).length
    simpa only [List.length_ofFn] using i.isLt⟩
  have hj : l.get j = ((cfOriginalS2ClusterFin31 F L) i).val := by
    rw [List.get_eq_getElem]
    change (List.ofFn (fun a => ((cfOriginalS2ClusterFin31 F L) a).val))[j.val] = _
    rw [List.getElem_ofFn]
  exact (cfActualListPrefix_split31 l j).trans (by rw [hj])

theorem cfOriginalS2ExpandedPrefix_inside31 (d : Vertex b m → ℤ)
    (i : Fin (F.aerials.card+F.grounds.card)) :
    let o := cfOriginalS2OuterVertexOrder31 F
    let t : CFOriginalS2OuterVertex31 F := .inr (cfOriginalS2MarkedGround31 F L)
    let j := (finSumFinEquiv t).val
    let l := cfOriginalS2ClusterVertexOrder31 F L
    cfActualRankPrefix31 (cfOriginalS2ExpandedAddress31 F L) d ((cfOriginalS2ClusterFin31 F L) i).val =
      (((o.take j).flatMap (cfOriginalS2ExpandedVertexBlock31 F L)).map d).sum +
        ((l.take i.val).map d).sum := by
  dsimp only
  exact cfOriginalS2ExpandedPrefix_insideSplit31 F L d _ _ _ _ _
    (cfActualFactorVertices_split31 _) (cfOriginalS2ClusterOrder_split31 F L i)

theorem cfOriginalS2ExpandedPrefix_survivor31 (d : Vertex b m → ℤ)
    (v : CFOriginalS2OutsideVertex31 F) :
    let o := cfOriginalS2OuterVertexOrder31 F
    let t := (cfOriginalS2OuterVertexEquiv31 F L).symm (some v)
    let j := (finSumFinEquiv t).val
    cfActualRankPrefix31 (cfOriginalS2ExpandedAddress31 F L) d v.val =
      (((o.take j).flatMap (cfOriginalS2ExpandedVertexBlock31 F L)).map d).sum := by
  dsimp only
  exact cfOriginalS2ExpandedPrefix_survivorSplit31 F L d _ _ v (cfActualFactorVertices_split31 _)

#print axioms cfActualFactorVertices_split31
#print axioms cfOriginalS2ClusterOrder_split31
#print axioms cfOriginalS2ExpandedPrefix_inside31
#print axioms cfOriginalS2ExpandedPrefix_survivor31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
