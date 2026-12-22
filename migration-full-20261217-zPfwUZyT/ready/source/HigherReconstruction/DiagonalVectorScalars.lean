import HigherReconstruction.DiagonalVectorLetters
import HigherReconstruction.DiagonalStrictMatrix

/-! # Scalar coordinates and the identity as actual zero-ary Hochschild cycles -/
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
variable [CharZero k] {a : Target k I} (ha : Mono 0 a)

def zeroLetter (ha : Mono 0 a) : All := encode (k:=k) (T:=∅) (n:=0) ⟨_,all_good' _ (scalar_wt a ha)⟩

omit [CharZero k] in
theorem read_zero : readM (zeroLetter ha) = scalar a := read_encode _

omit [CharZero k] in
theorem zero_grade : Grade g (-1) (zeroLetter ha) := by
  intro i hi
  have e : i.1 = 0 := homogeneous _ hi
  rw [g,e]
  decide

theorem scalar_central (b : I → P k I) :
    (fullSource b).presentation.Central (-1) (zeroLetter ha) := by
  intro i
  apply injective
  change readM (product k ∅ _ _) = readM (_ • product k ∅ _ _)
  rw [show (-1:ℤ)+1=0 by decide,zero_mul,sign_zero,one_smul,decode_mul,decode_mul,read_zero]
  exact Algebra.commutes a _

def scalarCycle (ha : Mono 0 a) (b : I → P k I) : (fullSource b).bar.cycles (-1) :=
  ⟨put g (-1) (zeroLetter ha),(DG.strict_iff (fullSource b).presentation _ _).mpr
    ⟨zero_grade ha,by
      apply injective
      change readM (deriv (noOmission b) (zeroLetter ha)) = readM 0
      rw [decode_d,read_zero,delta_scalar,map_zero],scalar_central ha b⟩⟩

def variableLetter (k : Type*) [Field k] (i : I) : L k (∅ : Finset I) :=
  zeroLetter (Mono.single (MvPowerSeries.X i : P k I) 0 (by decide : (2:ℤ)*0=0))

def axisCycle (b : I → P k I) (i : I) : (fullSource b).bar.cycles (-1) :=
  scalarCycle (Mono.single (MvPowerSeries.X i : P k I) 0 (by decide)) b

def identityCycle (b : I → P k I) : (fullSource b).bar.cycles (-1) := scalarCycle Mono.one b

theorem read_coordinate (k : Type*) [Field k] (i : I) :
    decode k ∅ (variableLetter k i) = coord k i := read_zero _

theorem scalar_action (b : I → P k I) :
    (pointCycle (noOmission b) ((fullSource b).bar.empty (-1) (scalarCycle ha b))).val.val =
      scalar a := by
  change realize k ∅ (put g (-1) (zeroLetter ha) 1) = _
  rw [put_one,realize_letter,read_zero]

#print axioms scalarCycle
#print axioms axisCycle
#print axioms identityCycle
#print axioms scalar_action
end Vector
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
end
