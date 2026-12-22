import HigherReconstruction.HHBarCharFrame
import HigherReconstruction.DiagonalSupertrace
import HigherReconstruction.FormalShiftDerivatives

/-! # Differentiate the entries of a genuine exterior endomorphism over k[[x]][u±] -/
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

def entry (j : I) (x : ordinary k I) : ordinary k I :=
  (LinearMap.toMatrixAlgEquiv (exteriorPiBasis (Target k I) I)).symm
    (Matrix.of fun r s => FormalDiagonalHessian.deriv j (coeffs x r s))

theorem coefficient (r s : Leg I) :
    coeffs (entry j x) r s = FormalDiagonalHessian.deriv j (coeffs x r s) := by
  rw [coeffs,← LinearMap.toMatrixAlgEquiv_apply,entry,AlgEquiv.apply_symm_apply,Matrix.of_apply]

omit [DecidableEq I] in
theorem sum (r s : Leg I) :
    coeffs (x+y) r s = coeffs x r s + coeffs y r s := by
  rw [coeffs,LinearMap.add_apply,map_add,Finsupp.add_apply]

theorem add : entry j (x+y) = entry j x + entry j y := by
  apply coeffs_ext
  intro r s
  rw [coefficient,sum,sum,map_add,coefficient,coefficient]

theorem mul : entry j (x*y) = entry j x * y + x * entry j y := by
  apply coeffs_ext
  intro r s
  rw [coefficient,sum,coeffs_mul,coeffs_mul,coeffs_mul,map_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [coefficient,coefficient]
  exact coefficientwise_mul (coordDeriv (R:=k) j) _ _

omit [Fintype I] in
theorem const (c : k) : FormalDiagonalHessian.deriv j (parameter I c) = 0 := by
  change FormalDiagonalHessian.deriv j (algebraMap k (Target k I) c) = 0
  exact Derivation.map_algebraMap _ _

theorem smul (c : k) : entry j (c • x) = c • entry j x := by
  apply coeffs_ext
  intro r s
  rw [coeff_smul,coeff_smul,coefficient,coeffs_smul,coeffs_smul,coefficient,
    Derivation.leibniz,const,smul_zero,add_zero,smul_eq_mul]

def field (j : I) : Module.End k (ordinary k I) where
  toFun := entry j
  map_add' := add j
  map_smul' c x := smul j x c

theorem field_mul :
    field j (x*y) = field j x * y + x * field j y := mul j x y

theorem field_coeff (r s : Leg I) :
    coeffs (field j x) r s = FormalDiagonalHessian.deriv j (coeffs x r s) := coefficient j x r s

#print axioms field
#print axioms field_mul
end Vector
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
end
