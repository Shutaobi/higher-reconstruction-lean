import HigherReconstruction.HHBarCharPair
import HigherReconstruction.DiagonalActionHochschild

/-! Evaluation of absolute Hochschild cohomology on the genuine stabilized point
depends only on the constant coefficients of a Koszul representative. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar DiagonalTower DiagonalOrdinary

universe u v w
variable {k : Type u} {I : Type v} {J : Type w} [Field k] [Fintype I] [DecidableEq I]
    {b : I → P k I}
open DiagonalRight DiagonalPhi DiagonalTensor DiagonalDGA DiagonalEnriched DiagonalComparison
  DiagonalClasses DiagonalEnd DiagonalResidue DiagonalAction
open CompletedMixedCoordinates CorrectedCycleLifts CompletedDiagonalCliffordMap
variable [CharZero k] {F : P k I} {n : ℤ}
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 125000

variable (hb : Splits F b) (R : Resolution (regularL hb)) (U : Resolution ((dgAlpha hb).res R.J))
theorem evaluation_same (a : KoszulResult hb R U) {x y : cycles (DiagonalForms.complex F) n}
    (h : constant k I x.val.val = constant k I y.val.val) :
    characteristic hb (hochschildResolution hb R U) n
        (a.equiv n (cls (DiagonalForms.complex F) n x)) =
      characteristic hb (hochschildResolution hb R U) n
        (a.equiv n (cls (DiagonalForms.complex F) n y)) := by
  obtain ⟨z,hz⟩ := lift_unit hb
  rw [characteristic_koszul hb R U a x z hz, characteristic_koszul hb R U a y z hz]
  exact class_at_origin _ _ (same_value hb h z)

theorem evaluation_zero (a : KoszulResult hb R U) {x : cycles (DiagonalForms.complex F) n}
    (h : constant k I x.val.val = 0) :
    characteristic hb (hochschildResolution hb R U) n
        (a.equiv n (cls (DiagonalForms.complex F) n x)) = 0 := by
  have t := evaluation_same hb R U a (x:=x) (y:=(0 : cycles (DiagonalForms.complex F) n)) (by
    change constant k I x.val.val = constant k I 0
    rw [h,map_zero])
  rw [map_zero,map_zero,map_zero] at t
  exact t

#print axioms evaluation_same
#print axioms evaluation_zero
end HigherReconstruction.Characteristic.K
