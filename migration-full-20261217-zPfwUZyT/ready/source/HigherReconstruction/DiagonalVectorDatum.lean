import HigherReconstruction.DiagonalVectorLetters
import HigherReconstruction.DiagonalStrictMatrix

/-! # The actual two Taylor coefficients ∂ⱼ and −∂ⱼd_K -/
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
open DiagonalBar (Grade letter₀)
local notation "All" => L k (∅ : Finset I)
local notation "readM" => decode k (∅ : Finset I)
variable [CharZero k]

def correction (b : I → P k I) (j : I) : All :=
  encode (k:=k) (T:=∅) (n:=1) ⟨_,all_good' _ (weight j _ (D_degree b))⟩

omit [CharZero k] in
theorem read_correction (b : I → P k I) : readM (correction b j) = field j (D b) :=
  read_encode _

theorem inner_coefficient (b : I → P k I) (i : Index k (∅ : Finset I)) :
    unary j (deriv (noOmission b) (letter₀ k i)) -
      deriv (noOmission b) (unary j (letter₀ k i)) =
      product k ∅ (correction b j) (letter₀ k i) -
        koszulSign k (g i + 1) • product k ∅ (letter₀ k i) (correction b j) := by
  have hx : wt i.1 (readM (letter₀ k i)) := (decode_atom i 1).1
  have ht : CompletedDiagonalOperators.parity (readM (letter₀ k i)) =
      koszulSign k i.1 • readM (letter₀ k i) :=
    (parity_twist _ _ hx).trans (DiagonalBar.twist_as_sign _ _)
  apply injective
  rw [map_sub,map_sub,map_smul,decode_mul,decode_mul,read_correction,
    read_unary,decode_d,decode_d,read_unary,inner,ht,g,sub_add_cancel,
    coeff_smul,smul_mul_assoc,coeff_smul]

def data (hb : Splits F b) (hj : coordDeriv (R:=k) j F = 0) :
    Corrected.Data (fullSource b) where
  a := unary j
  y := correction b j
  grades := unary_preserves j
  odd := by
    intro i hi
    have h : i.1 = 1 := homogeneous _ hi
    rw [g,h,sub_self]
  closed := by
    apply injective
    change readM (deriv (noOmission b) (correction b j)) = readM 0
    rw [decode_d,read_correction,corrected_closed j hb hj,map_zero]
  product := unary_product j
  inner := inner_coefficient j b

def velocity (hb : Splits F b) (hj : coordDeriv (R:=k) j F = 0) :
    (fullSource b).bar.cycles 0 := (data j hb hj).cycle

theorem velocity_formula (hb : Splits F b) (hj : coordDeriv (R:=k) j F = 0) :
    (velocity j hb hj).val =
      Corrected.unary g (unary j) - put g 0 (correction b j) := rfl

#print axioms data
#print axioms velocity
#print axioms velocity_formula
end Vector
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
end
