import HigherReconstruction.HRMarkedCFOriginalS2OuterSourceState31
import HigherReconstruction.HRMarkedCFOriginalS2OuterPrefixCollapse31

/-! At the genuine outside stage, collapsing the same actual parent
total degrees gives the exact child total degrees. The marked vertex
holds the inside product degree and no leftover inside source stock. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open Motion.Stokes.Configuration.Cross Motion.Stokes.Configuration.Cross.Matrix
open scoped Classical
variable {b m : ℕ} {G : Codim b m} (F : RealFace G) (L : F.Labels) (h : F.Clean)
variable {I : Type}
set_option maxHeartbeats 1650000

theorem cfOriginalS2ZeroInside_total31 (s : Axis b I → ℕ) (d : Vertex b m → ℤ)
    (zero : ∀ j ∈ F.aerials, s (j,none)=0) (v : Vertex b m)
    (hv : inside F.aerials F.grounds v) : total s d v = d v := by
  cases v with
  | inl j =>
    change j∈F.aerials at hv
    simp [total,duals,zero j hv]
  | inr j => simp [total,duals]

theorem cfOriginalS2OuterTotal_read31 (s : Axis b I → ℕ) (d : Vertex b m → ℤ)
    (zero : ∀ j ∈ F.aerials, s (j,none)=0) :
    cfOriginalS2OuterBlockDegree31 F L (total s d) =
      cfActualFactorTotalDegree31 (cfOriginalS2OuterStock31 F L s) (cfOriginalS2OuterBlockDegree31 F L d) := by
  let E := cfOriginalS2OuterVertexEquiv31 F L
  funext v
  cases he : E v with
  | none =>
    have hv : v=(Sum.inr (cfOriginalS2MarkedGround31 F L) : CFOriginalS2OuterVertex31 F) :=
      (cfOriginalS2OuterVertex_none31 F L v).mp he
    subst v
    simp only [cfActualFactorTotalDegree31,Sum.elim_inr,add_zero,cfOriginalS2OuterBlockDegree_mark31]
    apply congrArg List.sum
    apply List.map_congr_left
    intro a ha
    exact cfOriginalS2ZeroInside_total31 F s d zero a ((cfOriginalS2ClusterVertexOrder_mem31 F L a).mp ha)
  | some v' =>
    have hv : v=E.symm (some v') :=
      (E.symm_apply_apply v).symm.trans (congrArg E.symm he)
    subst v
    rw [cfOriginalS2OuterBlockDegree_survivor31,cfActualFactorTotalDegree31,cfOriginalS2OuterBlockDegree_survivor31]
    rcases v' with ⟨w,hw⟩
    cases w with
    | inl i =>
      let v₀ : {j : Fin (b+1) // j∉F.aerials} := ⟨i,hw⟩
      change d (.inl i) + -(s (i,none):ℤ) =
        d (.inl i) + -(s ((L.oa (L.oa.symm v₀)).val,none):ℤ)
      rw [Equiv.apply_symm_apply]
    | inr i => rfl

variable [DecidableEq I] [Fintype I]

theorem cfOriginalS2InnerCutToOuterTotal31 (s : Axis b I → ℕ) (d : Vertex b m → ℤ)
    (ci : CFOriginalS2InnerAxis31 F L h → Option I) (co : CFOriginalS2OutsideAxis31 F L h → Option I)
    (u : CFOriginalS2RefillSelection31 F L h)
    (live : consume s (cfActualArcSites31
      (cfOriginalS2InnerParentColouredWord31 F L h ci ++ cfOriginalS2OuterParentColouredWord31 F L h u co)) ≠ 0) :
    let l := cfOriginalS2InnerParentColouredWord31 F L h ci
    let s' := cfActualArcStockAfter31 s l
    let d' := cfActualArcBodyAfter31 d l
    cfOriginalS2OuterBlockDegree31 F L (total s' d') =
      cfActualFactorTotalDegree31 (cfOriginalS2OuterStock31 F L s') (cfOriginalS2OuterBlockDegree31 F L d') := by
  apply cfOriginalS2OuterTotal_read31 F L
  intro j hj
  have ee := cfOriginalS2InnerCut_stock31 F L h s ci co u live j (none : Option I)
  simpa only [if_pos hj] using ee

#print axioms cfOriginalS2ZeroInside_total31
#print axioms cfOriginalS2OuterTotal_read31
#print axioms cfOriginalS2InnerCutToOuterTotal31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
