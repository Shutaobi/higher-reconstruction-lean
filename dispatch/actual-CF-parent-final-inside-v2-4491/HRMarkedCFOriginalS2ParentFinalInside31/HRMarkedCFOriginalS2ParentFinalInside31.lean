import HigherReconstruction.HRMarkedCFOriginalS2ParentFinalValue31
import HigherReconstruction.HRMarkedCFOriginalS2OuterIncomingExactPath31

/-! At every actual cluster label, the ordered original parent
applies the same inside factor, then the literal assigned outside
derivatives in their original incoming order. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open Motion.Stokes.Configuration.Cross.Matrix Motion.Stokes.Configuration.OrderingSign
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open scoped Classical
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {b m : ℕ} {G : Codim b m} (F : RealFace G) (L : F.Labels) (h : F.Clean)
set_option maxHeartbeats 1600000

theorem cfOriginalS2ParentFinal_inside31 (P : Palette k I)
    (ci : CFOriginalS2InnerAxis31 F L h → Option I)
    (co : CFOriginalS2OutsideAxis31 F L h → Option I)
    (u : CFOriginalS2RefillSelection31 F L h)
    (x : Inputs (CFOriginalS2InnerVertex31 F) k I)
    (y : Inputs (CFOriginalS2OuterVertex31 F) k I) (i : Fin (F.aerials.card+F.grounds.card)) :
    let e := (finSumFinEquiv (m:=F.aerials.card) (n:=F.grounds.card)).symm
    let rs := cfOriginalS2OutsideMarkColours31 F L h co
    let p := (cfOriginalS2OutsideColourChoicesEquiv31 F L h co).symm u
    cfOriginalS2ParentFinalValue31 F L h P ci co u x y ((cfOriginalS2ClusterFin31 F L) i).val =
      Laurent.incoming P
        (cfActualFactorTargetRead31 P (cfActualInnerFactor31 F L h).factor ci x (e i))
        ((cfActualRefillTargetColours31 rs p i).map (fun r => (flag r).hit k)) := by
  dsimp only
  rw [cfOriginalS2ParentFinalValue31,cfActualArcIncomingAt_append31]
  have ho := cfOriginalS2OuterIncoming_exactPath31 F L h co u i
  dsimp only at ho
  rw [cfOriginalS2ClusterFin_eqInner31 F L i] at ho
  simp only [cfActualArcIncomingAt31,cfOriginalS2ClusterFin_eqInner31,
    cfOriginalS2MergedInput_inside31,cfOriginalS2InnerIncoming_inside31,ho,cfActualFactorTargetRead31]

#print axioms cfOriginalS2ParentFinal_inside31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
