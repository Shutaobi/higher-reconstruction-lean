import HigherReconstruction.DiagonalVectorEntries

/-! # The Laurent variable is fixed; parity commutes; the defect of d is inner -/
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

omit [Fintype I] in
theorem mono {s : Target k I} (hs : Mono p s) :
    Mono p (FormalDiagonalHessian.deriv j s) := by
  intro q hq
  change coordDeriv (R:=k) j (s q) = 0
  rw [hs q hq,map_zero]

theorem weight (hx : wt p x) : wt p (field j x) := by
  intro r s
  change Mono _ (coeffs (field j x) r s)
  rw [field_coeff]
  exact mono j (hx r s)

theorem parity_map :
    field j (CompletedDiagonalOperators.parity x) = CompletedDiagonalOperators.parity (field j x) := by
  apply coeffs_ext
  intro r s
  rw [field_coeff,coeffs_parity,coeffs_parity,field_coeff]
  unfold DiagonalWeights.twist
  split <;> split <;> simp only [map_neg]

theorem inner (b : I → P k I) :
    field j (delta (D b) x) - delta (D b) (field j x) =
      field j (D b) * x - CompletedDiagonalOperators.parity x * field j (D b) := by
  rw [delta_apply,delta_apply,map_sub,field_mul,field_mul,parity_map]
  abel

theorem field_one : field j (1 : ordinary k I) = 0 := by
  have e := field_mul j (1 : ordinary k I) 1
  rw [one_mul,one_mul,mul_one] at e
  exact add_left_cancel ((add_zero _).trans e).symm

theorem scalar_map (u : Target k I) :
    field j (scalar u : ordinary k I) = scalar (FormalDiagonalHessian.deriv j u) := by
  apply coeffs_ext
  intro r s
  rw [field_coeff]
  change FormalDiagonalHessian.deriv j (coeffs (u • (1 : ordinary k I)) r s) =
    coeffs ((FormalDiagonalHessian.deriv j u) • (1 : ordinary k I)) r s
  rw [coeffs_smul,coeffs_smul]
  have e : FormalDiagonalHessian.deriv j (coeffs (1 : ordinary k I) r s) = 0 := by
    rw [← field_coeff,field_one,coeffs,LinearMap.zero_apply,map_zero,Finsupp.zero_apply]
  rw [Derivation.leibniz,e,smul_zero,zero_add,smul_eq_mul,mul_comm]

#print axioms weight
#print axioms inner
#print axioms scalar_map
end Vector
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
end
