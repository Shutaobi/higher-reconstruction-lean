import HigherReconstruction.DiagonalVectorDatum
import HigherReconstruction.HHBarCharBiCocycle

/-! # Read the actual corrected point representative before cohomology. -/
noncomputable section

namespace HigherReconstruction.Characteristic.K.Axis.MatrixBar
open FormalDiagonalHessian FormalDiagonalSubstitution FormalSeriesPartial
  DiagonalPowerBoxes DiagonalOrdinary DiagonalWeights DiagonalMixed
open BarTriangular BarCoderivation
universe u v
variable {k : Type u} [Field k] [CharZero k]
  {I : Type v} [Fintype I] [DecidableEq I] {b : I → P k I} {F : P k I}
variable (hb : Splits F b) (j : I) (hj : coordDeriv (R:=k) j F = 0)

set_option maxHeartbeats 360000
set_option maxRecDepth 5000
local notation "V₀" => Vector.velocity j hb hj
/-- The projection to the cogenerators, not the entire coderivation. -/
theorem velocity_symbol_read (z : Words k (Index k (∅ : Finset I))) :
    _root_.HigherReconstruction.Characteristic.DiagonalBar.symbol V₀ z =
      Vector.unary j (corestrict z) -
        (BarTriangular.counit k (Index k (∅ : Finset I)) z) • Vector.correction b j := by
  change corestrict ((Vector.velocity j hb hj).val z) = _
  rw [Vector.velocity_formula,LinearMap.sub_apply,map_sub,
    Characteristic.Corrected.unary_read,Characteristic.put_read]

#print axioms velocity_symbol_read
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
end
