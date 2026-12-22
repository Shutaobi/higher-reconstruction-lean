import HigherReconstruction.HRMarkedCFActualFactorRankPrefix31
import HigherReconstruction.HRMarkedCFOriginalS2MergedInput31

/-! Along the literal inside block the original expanded parent
prefix is its true earlier outside degree plus the actual inner
factor prefix. Clear all preceding outside blocks only when their
original vertex degrees agree. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open Motion.Stokes.Configuration.OrderingSign
open scoped Classical
variable {b m : ℕ} {G : Codim b m} (F : RealFace G) (L : F.Labels)
set_option maxHeartbeats 1500000

def cfOriginalS2BeforeMarkSum31 (d : Vertex b m → ℤ) : ℤ :=
  let t : CFOriginalS2OuterVertex31 F := .inr (cfOriginalS2MarkedGround31 F L)
  ((((cfOriginalS2OuterVertexOrder31 F).take (cfActualFactorRank31 t)).flatMap
    (cfOriginalS2ExpandedVertexBlock31 F L)).map d).sum

theorem cfOriginalS2ClusterOrder_map31 :
    (cfActualFactorVertices31 F.aerials.card F.grounds.card).map
      (fun v => ((cfOriginalS2InnerVertexEquiv31 F L) v).val) = cfOriginalS2ClusterVertexOrder31 F L := by
  simp only [cfActualFactorVertices_index31,List.map_ofFn,cfOriginalS2ClusterVertexOrder31,
    cfOriginalS2ClusterFin_eqInner31]
  exact congrArg List.ofFn (funext fun _ => rfl)

theorem cfOriginalS2InnerRankPrefix31 (d : Vertex b m → ℤ) (v : CFOriginalS2InnerVertex31 F) :
    cfActualRankPrefix31 (cfOriginalS2ExpandedAddress31 F L) d ((cfOriginalS2InnerVertexEquiv31 F L) v).val =
      cfOriginalS2BeforeMarkSum31 F L d +
        cfActualRankPrefix31 cfActualFactorRank31 (fun u => d ((cfOriginalS2InnerVertexEquiv31 F L) u).val) v := by
  have he := cfOriginalS2ExpandedPrefix_inside31 F L d (finSumFinEquiv v)
  simp only [cfOriginalS2ClusterFin_eqInner31,Equiv.symm_apply_apply] at he
  rw [he,cfOriginalS2BeforeMarkSum31,cfActualFactorRankPrefix31,
    ← cfOriginalS2ClusterOrder_map31 F L,← List.map_take,List.map_map]
  rfl

theorem cfOriginalS2BeforeMark_extOutside31 (d e : Vertex b m → ℤ)
    (H : ∀ v : CFOriginalS2OutsideVertex31 F, d v.val = e v.val) :
    cfOriginalS2BeforeMarkSum31 F L d = cfOriginalS2BeforeMarkSum31 F L e := by
  let t : CFOriginalS2OuterVertex31 F := .inr (cfOriginalS2MarkedGround31 F L)
  let l := cfOriginalS2OuterVertexOrder31 F
  let p := l.take (cfActualFactorRank31 t)
  let q := l.drop (cfActualFactorRank31 t+1)
  let B := cfOriginalS2ExpandedVertexBlock31 F L
  have hl : l = p++t::q := cfActualFactorVertices_split31 t
  have hn : l.Nodup := cfActualFactorVertices_nodup31 _ _
  have hz : t∉p := fun hm =>
    (List.nodup_append.mp (hl ▸ hn)).2.2 t hm t List.mem_cons_self rfl
  change ((p.flatMap B).map d).sum = ((p.flatMap B).map e).sum
  apply congrArg List.sum
  apply List.map_congr_left
  intro w hw
  obtain ⟨v,hv,hw⟩ := List.mem_flatMap.mp hw
  cases hh : (cfOriginalS2OuterVertexEquiv31 F L) v with
  | none =>
    have z : v=t := (cfOriginalS2OuterVertex_none31 F L v).mp hh
    exact (hz (z ▸ hv)).elim
  | some z =>
    change w ∈ cfOriginalS2ExpandedVertexBlock31 F L v at hw
    have e : w=z.val := by simpa [cfOriginalS2ExpandedVertexBlock31,hh] using hw
    exact e.symm ▸ H z

#print axioms cfOriginalS2ClusterOrder_map31
#print axioms cfOriginalS2InnerRankPrefix31
#print axioms cfOriginalS2BeforeMark_extOutside31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
