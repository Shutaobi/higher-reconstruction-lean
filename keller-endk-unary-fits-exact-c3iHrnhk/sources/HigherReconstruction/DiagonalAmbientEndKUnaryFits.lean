import HigherReconstruction.DiagonalAmbientDerivativePoint
import HigherReconstruction.DiagonalAmbientDerivativeWalkLinear
import HigherReconstruction.DiagonalAmbientEndKShortReads
import HigherReconstruction.DiagonalWalkPoint

/-! # The actual one-letter point coefficient at its transported output degree. -/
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

set_option maxHeartbeats 1250000
set_option maxRecDepth 6800

namespace FirstJet.Chart
variable {T : Finset I} (C : Chart T b) (j : I) (hj : coordDeriv (R:=k) j C.F = 0)
local notation "B" => Table.single (ordinaryAlgebra b)
local notation "P₀" => (fun x : C.geometry.Obj => Subtype.val x)
local notation "A" => (Z2.chartCorrectedCycle P₀ j hj)
local notation "W" => (Signed.toWalk (fullFrame b) (Vector.velocity j C.hb hj))

/-- The unary case on the literal full one-object inclusion. The fixed
degree computation is transported through a motive in the output index,
rather than substituting a variable occurring in the input arrow. -/
theorem velocity_fits_actual_point_one {x y : Unit} {p n : ℤ}
    (a : (ordinaryK b).X p)
    (e : (Walk.cons (L:=B) (z:=y) a (.nil x)).deg + 1 = n) :
    C.wholeIn.push x y n ((W).terms (Walk.cons (z:=y) a (.nil x)) e) =
      (A).terms ((Walk.cons (L:=B) (z:=y) a (.nil x)).map C.wholeIn)
        (by rw [Walk.deg_map]; exact e) := by
  let u : Walk B x y := Walk.cons a (.nil x)
  let Q (m : ℤ) : Prop :=
    ∀ h : u.deg + 1 = m,
      C.wholeIn.push x y m ((W).terms u h) =
        (A).terms (u.map C.wholeIn) (by rw [Walk.deg_map]; exact h)
  have hQ : Q p := by
    intro h
    change C.wholeIn.push x y p ((W).terms (Walk.cons (z:=y) a (.nil x))
      (by rw [Walk.deg_cons,Walk.deg_nil]; omega)) =
      Z2.chartCorrectedTerms P₀ j
        (Walk.cons (C.wholeIn.push x y p a) (.nil _)) (n:=p)
        (by rw [Walk.deg_cons,Walk.deg_nil]; omega)
    rw [velocity_term_one,Z2.chartCorrectedTerms_one]
    exact (point_derivative_agrees C.hb j p a).symm
  have ep : p = n := by
    simpa only [Walk.deg_cons,Walk.deg_nil,add_zero,sub_add_cancel] using e
  exact (Eq.mp (congrArg Q ep) hQ) e

#print axioms velocity_fits_actual_point_one
end FirstJet.Chart
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
end
