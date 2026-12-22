import HigherReconstruction.DiagonalJetDirection

/-! # First coefficients of an odd point matrix and directional evaluation -/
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
open FormalCoordinateErasure FormalSeriesPartial
namespace FirstJet
variable {m n : ℕ} {s : ℤ} {u v : End k I}
local notation "Ef" => Point.E (omitted0 k T)
local notation "em" => omitted0 k T

def lin (T : Finset I) (u : End k I) (i : T) : k := const k I (del k i u)

omit [Fintype I] [DecidableEq I] in
theorem const_smul (r : k) (u : End k I) :
    const k I (atom r • u) = r * const k I u := by
  change vac k I (atom r • u) 0 = _
  rw [map_smul,smul_eq_mul,atom,AddMonoidAlgebra.single_zero_mul_apply]
  rfl

omit [Fintype I] in
theorem const_direction (a : T → k) (u : End k I) :
    const k I (direction a u) = ∑ j : T, lin T u j * a j := by
  rw [direction_apply,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [const_smul,mul_comm]
  rfl

omit [Fintype I] in
theorem lin_add (i : T) : lin T (u+v) i = lin T u i + lin T v i := by
  rw [lin,lin,lin,map_add,map_add]

omit [Fintype I] in
theorem lin_smul (r : k) (i : T) : lin T (atom r • u) i = r * lin T u i := by
  rw [lin,lin,map_smul,const_smul]

omit [Fintype I] in
theorem lin_zero (h : u ∈ Ef 2) (i : T) : lin T u i = 0 :=
  const_zero (del_mem (m:=1) i h)

#print axioms const_smul
#print axioms const_direction
#print axioms lin_zero
end FirstJet
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
end
