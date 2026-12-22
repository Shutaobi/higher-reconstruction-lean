import HigherReconstruction.HRMarkedCFActualArcOutputBodyRead31
import HigherReconstruction.HRMarkedCFOriginalS2MergedInput31
import HigherReconstruction.HRMarkedCFOriginalS2FactorIncomingWords31

/-! After the literal original inside word, its ordered body degrees
are those of the same actual inside coefficient used in the original
signed refill formula. No separately chosen homogeneous basis. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open Motion.Stokes.Configuration.Cross.Matrix
open scoped Classical
variable {b m : ℕ} {G : Codim b m} (F : RealFace G) (L : F.Labels) (h : F.Clean)
variable {I : Type}

theorem cfOriginalS2AfterInnerDegree_read31 (ci : CFOriginalS2InnerAxis31 F L h → Option I)
    (d : CFOriginalS2InnerVertex31 F → Angle.Pair) (e : CFOriginalS2OuterVertex31 F → Angle.Pair) :
    let z := cfOriginalS2MergedInput31 F L d e
    let d' := cfActualArcBodyAfter31 (fun v => (z v).1) (cfOriginalS2InnerParentColouredWord31 F L h ci)
    let D := cfActualFactorTargetDegree31 (cfActualInnerFactor31 F L h).factor ci d ∘
      (finSumFinEquiv (m:=F.aerials.card) (n:=F.grounds.card)).symm
    (fun i => d' ((cfOriginalS2ClusterFin31 F L) i).val) = fun i => (D i).1 := by
  dsimp only
  rw [cfActualArcBodyAfter_output31]
  funext i
  simp only [cfActualArcOutputBidegree31,cfOriginalS2ClusterFin_eqInner31,
    cfOriginalS2MergedInput_inside31,cfOriginalS2InnerIncoming_inside31,
    cfActualFactorTargetDegree31,Function.comp_apply]

#print axioms cfOriginalS2AfterInnerDegree_read31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
