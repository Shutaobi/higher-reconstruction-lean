import HigherReconstruction.HRMarkedCFOriginalS2AfterInnerDegree31
import HigherReconstruction.HRMarkedCFOriginalS2OutsideExtraPhase31
import HigherReconstruction.HRMarkedCFOriginalS2RefillSummandRead31

/-! The extra inside-block phase during the genuinely reattached
outside word is the already verified dynamic signed refill exponent,
starting in the exact same original inside output degree state. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open Motion.Stokes.Configuration.Cross.Matrix Motion.Stokes.Configuration.OrderingSign
open scoped Classical
variable {b m : ℕ} {G : Codim b m} (F : RealFace G) (L : F.Labels) (h : F.Clean)
variable {I : Type}
set_option maxHeartbeats 1700000

theorem cfOriginalS2OutsideExtraPhase_atInnerCut31 (u : CFOriginalS2RefillSelection31 F L h)
    (ci : CFOriginalS2InnerAxis31 F L h → Option I) (co : CFOriginalS2OutsideAxis31 F L h → Option I)
    (d : CFOriginalS2InnerVertex31 F → Angle.Pair) (e : CFOriginalS2OuterVertex31 F → Angle.Pair) :
    let z := cfOriginalS2MergedInput31 F L d e
    let d' := cfActualArcBodyAfter31 (fun v => (z v).1) (cfOriginalS2InnerParentColouredWord31 F L h ci)
    cfOriginalS2OutsideExtraPhase31 F L h u co d' (cfActualFactorSlots31 (cfActualOutsideFactor31 F L h).factor) =
      cfOriginalS2RefillExponent31 F L h ci co u d := by
  dsimp only
  let z := cfOriginalS2MergedInput31 F L d e
  let d' := cfActualArcBodyAfter31 (fun v => (z v).1) (cfOriginalS2InnerParentColouredWord31 F L h ci)
  let D := cfActualFactorTargetDegree31 (cfActualInnerFactor31 F L h).factor ci d ∘
    (finSumFinEquiv (m:=F.aerials.card) (n:=F.grounds.card)).symm
  have h : cfOriginalS2InnerOnFin31 F L d' = fun i => (D i).1 :=
    cfOriginalS2AfterInnerDegree_read31 F L h ci d e
  rw [cfOriginalS2OutsideExtraPhase_packed31,cfOriginalS2OuterPackedWord_full31,h,
    ← cfActualRefillPackedPhase_read31]
  rfl

#print axioms cfOriginalS2OutsideExtraPhase_atInnerCut31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
