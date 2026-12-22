import HigherReconstruction.DiagonalVectorLaw

/-! # d² = uF forces the correction to be closed in an omitted direction -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.Axis.MatrixBar
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar DiagonalTower DiagonalOrdinary
open DiagonalRight DiagonalPhi DiagonalTensor DiagonalDGA DiagonalComparison
  DiagonalClasses DiagonalEnd DiagonalResidue DiagonalAction
open CompletedMixedCoordinates CorrectedCycleLifts CompletedDiagonalCliffordMap
open CompletedDiagonalSymbol CompletedDiagonalEquiv EndDiagonalTwoSymbols CorrectedLiftProduct
  KoszulExteriorCone DiagonalRegularCoefficients
open BarTriangular BarCoderivation BarDesuspension HHBarMap
open DiagonalBar (Frame)
universe u v
variable {k : Type u} {I : Type v} [Field k] [Fintype I] [DecidableEq I]
    {b : I → P k I} {T : Finset I} {F : P k I} {p q : ℤ}
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 125000
open scoped Classical
open FormalSeriesPartial
namespace Vector
variable (j : I) (x y : ordinary k I)

theorem corrected_closed (hb : Splits F b) (hj : coordDeriv (R:=k) j F = 0) :
    delta (D b) (field j (D b)) = 0 := by
  have e : field j (D b * D b) = 0 := by
    rw [D_square b hb,scalar_map,FormalDiagonalHessian.deriv,periodicDeriv_single,hj,
      AddMonoidAlgebra.single_zero,scalar,map_zero]
  have h : CompletedDiagonalOperators.parity (field j (D b)) = -field j (D b) := by
    rw [← parity_map,D_odd,map_neg]
  rw [field_mul,add_comm] at e
  rw [delta_apply,h,Point.negmul,sub_neg_eq_add,e]

def coord (k : Type*) [Field k] (i : I) : ordinary k I :=
  scalar (AddMonoidAlgebra.single 0 (MvPowerSeries.X i : P k I))

omit [DecidableEq I] in
theorem scalar_wt (u : Target k I) (hu : Mono 0 u) : wt 0 (scalar u : ordinary k I) := by
  intro a b
  rw [scalar_apply]
  exact scalar_coord _ _ _ _ hu

omit [DecidableEq I] in
theorem coord_wt (k : Type*) [Field k] (i : I) : wt 0 (coord k i) :=
  scalar_wt _ (Mono.single _ _ (by decide))

theorem derivative_coord (i : I) :
    field j (coord k i) = if j = i then 1 else 0 := by
  rw [coord,scalar_map,FormalDiagonalHessian.deriv,periodicDeriv_single,
    FormalShiftDerivatives.coord_X]
  split
  · change scalar (1 : Target k I) = (1 : ordinary k I)
    rw [scalar,map_one]
  · rw [AddMonoidAlgebra.single_zero,scalar,map_zero]

#print axioms corrected_closed
#print axioms coord_wt
#print axioms derivative_coord
end Vector
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
end
