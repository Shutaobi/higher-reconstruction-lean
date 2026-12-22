import HigherReconstruction.PeifferCountOperator
import HigherReconstruction.DiagonalTargetPoint
import HigherReconstruction.DiagonalBRTVObjects

/-! A new read of the existing coefficient operator at the literal
folded point. The original periodized operator already commutes with
the change of field. Only the finite parity matrix entry is evaluated
at one; the periodized differential is not replaced. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small
open MvPowerSeries FormalDiagonalHessian DiagonalMixed DiagonalPoint
  DiagonalTower DiagonalExterior ExteriorFiniteBasis DiagonalOrdinary
  LaurentEvaluateOne PointRecovery PointRecovery.Morita
universe u v w
variable {k : Type u} {l : Type v} {I : Type w} [Field k] [Field l]

theorem pointFoldPeriod_evalOne21 (ι : k →+* l) (z : Target k I) :
    evalOne (P l I) (periods ι I z) = MvPowerSeries.map ι (evalOne (P k I) z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | single n a => rw [single ι, evalOne_single, evalOne_single]

variable [Fintype I] {F : P k I} {b : I → P k I}

theorem literalPointFoldD_entry21 (hb : Splits F b) (i j : Leg I) :
    (Z2.fold (PointRecovery.point hb)).D i j =
      evalOne (P k I) (coeffs (D b) i j) := rfl

theorem literalPointFoldD_coefficientEntry21 (ι : k →+* l) (hb : Splits F b)
    (i j : Leg I) :
    (Z2.fold (PointRecovery.point ((split_iff ι F b).mpr hb))).D i j =
      MvPowerSeries.map ι ((Z2.fold (PointRecovery.point hb)).D i j) := by
  rw [literalPointFoldD_entry21, literalPointFoldD_entry21, ← on_D ι b]
  change evalOne (P l I) (coeffs (changeRing I (periods ι I) (D b)) i j) =
    MvPowerSeries.map ι (evalOne (P k I) (coeffs (D b) i j))
  rw [change_coeffs, pointFoldPeriod_evalOne21]

theorem literalPointFoldD_coefficient21 (ι : k →+* l) (hb : Splits F b) :
    (Z2.fold (PointRecovery.point ((split_iff ι F b).mpr hb))).D =
      (Z2.fold (PointRecovery.point hb)).D.map (MvPowerSeries.map ι) := by
  ext i j
  exact literalPointFoldD_coefficientEntry21 ι hb i j

#print axioms pointFoldPeriod_evalOne21
#print axioms literalPointFoldD_entry21
#print axioms literalPointFoldD_coefficientEntry21
#print axioms literalPointFoldD_coefficient21
end HigherReconstruction.ContactDescent.Small
end
