import HigherReconstruction.HRMarkedCFActualArcPrefixStateAppend31
import HigherReconstruction.HRMarkedCFOriginalS2ActualWordSides31

/-! At the real inner/outer cut of a live original parent τ, all
inside dual stock has already been consumed. The original outside
source stock and outside bodies are unchanged. This is the genuine
state at which the two child signs and marked Leibniz phase separate. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open Motion.Stokes.Configuration.Cross Motion.Stokes.Configuration.Cross.Matrix
open scoped Classical
variable {b m : ℕ} {G : Codim b m} (F : RealFace G) (L : F.Labels) (h : F.Clean)
variable {I : Type} [Fintype I] [DecidableEq I]
set_option maxHeartbeats 1550000

theorem cfOriginalS2InnerCut_stock31 (s : Axis b I → ℕ)
    (ci : CFOriginalS2InnerAxis31 F L h → Option I) (co : CFOriginalS2OutsideAxis31 F L h → Option I)
    (u : CFOriginalS2RefillSelection31 F L h)
    (live : consume s (cfActualArcSites31
      (cfOriginalS2InnerParentColouredWord31 F L h ci ++ cfOriginalS2OuterParentColouredWord31 F L h u co)) ≠ 0)
    (i : Fin (b+1)) (r : Option I) :
    cfActualArcStockAfter31 s (cfOriginalS2InnerParentColouredWord31 F L h ci) (i,r) =
      if i ∈ F.aerials then 0 else s (i,r) := by
  let l := cfOriginalS2InnerParentColouredWord31 F L h ci
  let z := cfOriginalS2OuterParentColouredWord31 F L h u co
  by_cases hi : i ∈ F.aerials
  · have hout (a : CFActualColouredArc31 b m I) (ha : a∈z) : a.1.1≠i :=
      fun e => (cfOriginalS2OuterWord_source31 F L h co u a ha) (e.symm ▸ hi)
    have hz : cfActualArcStockAfter31 s (l++z) (i,r)=0 := by
      rw [cfActualArcStockAfter_zero31 s (l++z) live]
      rfl
    rw [cfActualArcStockAfter_append31,cfActualArcStockAfter_sourceUntouched31 _ z i r hout] at hz
    simpa only [if_pos hi] using hz
  · have hin (a : CFActualColouredArc31 b m I) (ha : a∈l) : a.1.1≠i :=
      fun e => hi (e ▸ (cfOriginalS2InnerWord_source31 F L h ci a ha))
    simpa only [if_neg hi] using cfActualArcStockAfter_sourceUntouched31 s l i r hin

omit [Fintype I] [DecidableEq I] in
theorem cfOriginalS2InnerCut_bodyOutside31 (d : Vertex b m → ℤ)
    (ci : CFOriginalS2InnerAxis31 F L h → Option I) (v : CFOriginalS2OutsideVertex31 F) :
    cfActualArcBodyAfter31 d (cfOriginalS2InnerParentColouredWord31 F L h ci) v.val = d v.val := by
  apply cfActualArcBodyAfter_untouched31
  intro a ha eq
  exact v.property (eq ▸ (cfOriginalS2InnerWord_target31 F L h ci a ha))

#print axioms cfOriginalS2InnerCut_stock31
#print axioms cfOriginalS2InnerCut_bodyOutside31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
