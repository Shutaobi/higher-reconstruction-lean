import HigherReconstruction.DiagonalAmbientDerivativePointRepresentative

/-! # The canonical point-side Hochschild class of the actual restricted derivative. -/
noncomputable section

namespace HigherReconstruction.Characteristic.K.Axis.MatrixBar
open FormalDiagonalHessian FormalDiagonalSubstitution FormalSeriesPartial
  DiagonalPowerBoxes DiagonalOrdinary DiagonalWeights DiagonalMixed
open PointRecovery.Morita PointRecovery.Morita.Table PointRecovery.Morita.Table.Walk
open BarTriangular BarCoderivation BarMarked
open Characteristic.DiagonalBar.Paint

universe u v
variable {k : Type u} [Field k] [CharZero k]
  {I : Type v} [Fintype I] [DecidableEq I] {b : I → P k I} {F : P k I}

set_option maxHeartbeats 800000
set_option maxRecDepth 6800

namespace FirstJet.Chart
variable {T : Finset I} (C : Chart T b) (j : I) (hj : coordDeriv (R:=k) j C.F = 0)
local notation "P₀" => (fun x : C.geometry.Obj => Subtype.val x)
local notation "A" => (Z2.chartCorrectedCycle P₀ j hj)

/-- In the canonical coderivation quotient at shifted degree zero,
the actual restricted derivative has the selected velocity class.
No ambient presentation or Keller comparison is used. -/
theorem ambient_derivative_restrict_bar_class :
    (fullSource b).bar.cls 0
      (Signed.toBar (p:=0) (fullFrame b) (Table.Walk.Cycle.restrict C.whole_total A)) =
      (fullSource b).bar.cls 0 (Vector.velocity j C.hb hj) := by
  have hr := congrArg (Signed.toBar (p:=0) (fullFrame b))
    (ambient_derivative_restrict_eq_velocity C j hj)
  exact congrArg (fun z => (fullSource b).bar.cls 0 z)
    (hr.trans ((Signed.cycles (fullFrame b) 0).right_inv (Vector.velocity j C.hb hj)))

#print axioms ambient_derivative_restrict_bar_class
end FirstJet.Chart
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
end
