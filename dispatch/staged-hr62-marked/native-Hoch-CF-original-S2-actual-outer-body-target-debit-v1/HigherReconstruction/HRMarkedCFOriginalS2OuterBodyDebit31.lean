import HigherReconstruction.HRMarkedCFActualListSingleDebit31
import HigherReconstruction.HRMarkedCFOriginalS2OuterPrefixCollapse31
import HigherReconstruction.HRMarkedCFOriginalS2RefilledEndpoints31
import HigherReconstruction.HRMarkedCFActualArcRankDegree31

/-! Collapse the actual target degree debit of a refilled outside
arrow to the same literal outer edge. A marked target hits exactly
once in its original inner vertex block; a survivor hits exactly
its own singleton block. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open Motion.Stokes.Configuration.Cross.Matrix Motion.Stokes.Configuration.OrderingSign
open scoped Classical
variable {b m : ℕ} {G : Codim b m} (F : RealFace G) (L : F.Labels) (h : F.Clean)
variable {I : Type}
set_option maxHeartbeats 1600000

theorem cfOriginalS2OuterBlock_containsTarget31 (u : CFOriginalS2RefillSelection31 F L h)
    (i : CFOriginalS2OutsideAxis31 F L h) (v : CFOriginalS2OuterVertex31 F) :
    (cfOriginalS2RefillOutsideArc31 F L h i (u i)).2 ∈ cfOriginalS2ExpandedVertexBlock31 F L v ↔
      ((cfActualOutsideFactor31 F L h).factor.edge i).2=v := by
  let E := cfOriginalS2OuterVertexEquiv31 F L
  cases he : E v with
  | none =>
    have he' : (cfOriginalS2OuterVertexEquiv31 F L) v=none := he
    have hv := (cfOriginalS2OuterVertex_none31 F L v).mp he'
    rw [cfOriginalS2ExpandedVertexBlock31,he',cfOriginalS2ClusterVertexOrder_mem31,
      cfOriginalS2OuterRefillTarget_marked31,hv]
  | some z =>
    have he' : (cfOriginalS2OuterVertexEquiv31 F L) v=some z := he
    have hz : E.symm (some z)=v := (congrArg E.symm he).symm.trans (E.symm_apply_apply v)
    rw [cfOriginalS2ExpandedVertexBlock31,he',List.mem_singleton,
      cfOriginalS2OuterRefillTarget_survivor31]
    exact (congrArg (fun t => ((cfActualOutsideFactor31 F L h).factor.edge i).2=t) hz).to_iff

theorem cfOriginalS2OuterBody_step31 (u : CFOriginalS2RefillSelection31 F L h)
    (i : CFOriginalS2OutsideAxis31 F L h) (r : Option I) (d : Vertex b m → ℤ) :
    cfOriginalS2OuterBlockDegree31 F L (cfActualArcBody31 (cfOriginalS2RefillOutsideArc31 F L h i (u i)) r d) =
      cfActualRankDebit31 (cfOriginalS2OuterBlockDegree31 F L d)
        ((cfActualOutsideFactor31 F L h).factor.edge i).2 (axisDegree r) := by
  let a := cfOriginalS2RefillOutsideArc31 F L h i (u i)
  let t := ((cfActualOutsideFactor31 F L h).factor.edge i).2
  have ha : cfActualArcBody31 a r d = cfActualRankDebit31 d a.2 (axisDegree r) := by
    funext w
    by_cases h : w=a.2
    · have h' := h.symm
      simp only [cfActualArcBody31,cfActualRankDebit31,if_pos h,if_pos h']
    · have h' := Ne.symm h
      simp only [cfActualArcBody31,cfActualRankDebit31,if_neg h,if_neg h']
  funext v
  change cfOriginalS2OuterBlockDegree31 F L (cfActualArcBody31 a r d) v =
    cfActualRankDebit31 (cfOriginalS2OuterBlockDegree31 F L d) t (axisDegree r) v
  rw [ha,cfOriginalS2OuterBlockDegree31,
    cfActualListSingleDebit31 d _ (cfOriginalS2ExpandedVertexBlock_nodup31 F L v)]
  simp only [cfActualRankDebit31,cfOriginalS2OuterBlockDegree31]
  have he : a.2 ∈ cfOriginalS2ExpandedVertexBlock31 F L v ↔ t=v :=
    cfOriginalS2OuterBlock_containsTarget31 F L h u i v
  by_cases hv : v=t
  · rw [if_pos hv,if_pos (he.mpr hv.symm)]
  · rw [if_neg hv,if_neg (fun e => hv (he.mp e).symm)]

#print axioms cfOriginalS2OuterBlock_containsTarget31
#print axioms cfOriginalS2OuterBody_step31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
