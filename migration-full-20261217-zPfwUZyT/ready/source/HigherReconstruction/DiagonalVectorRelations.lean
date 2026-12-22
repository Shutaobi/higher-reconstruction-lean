import HigherReconstruction.DiagonalVectorDatum
import HigherReconstruction.DiagonalVectorScalars

/-! # The coordinate/derivative bracket table on the full endomorphism algebra -/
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

def z (b : I → P k I) (i : I) : (fullSource b).bar.HH (-1) :=
  (fullSource b).bar.cls (-1) (axisCycle b i)

def one (b : I → P k I) : (fullSource b).bar.HH (-1) :=
  (fullSource b).bar.cls (-1) (identityCycle b)

def v (hb : Splits F b) (hj : coordDeriv (R:=k) j F = 0) : (fullSource b).bar.HH 0 :=
  (fullSource b).bar.cls 0 (velocity j hb hj)

theorem zz (b : I → P k I) (i j : I) :
    (fullSource b).bar.bracket (-1) (-1) (z b i) (z b j) = 0 :=
  (fullSource b).bar.strict_constants (v:=variableLetter k i) (w:=variableLetter k j) rfl rfl

theorem vz (hb : Splits F b) (hj : coordDeriv (R:=k) j F = 0) (i : I) :
    (fullSource b).bar.bracket 0 (-1) (v j hb hj) (z b i) =
      if j=i then one b else 0 := by
  have h : Grade g (-1) (variableLetter k i) := zero_grade _
  have e : readM ((data j hb hj).a (variableLetter k i)) = if j=i then 1 else 0 := by
    change readM (unary j _) = _
    rw [read_unary,read_coordinate,derivative_coord]
  split
  · next yes =>
    rw [if_pos yes] at e
    have u : (data j hb hj).a (variableLetter k i) =
        zeroLetter (Mono.one (A:=P k I)) := by
      apply injective
      rw [e,read_zero,scalar,map_one]
    exact (data j hb hj).bracket h (axisCycle b i) (identityCycle b) rfl (by rw [u]; rfl)
  · next no =>
    rw [if_neg no] at e
    exact (data j hb hj).none h (axisCycle b i) rfl (injective (e.trans (map_zero _).symm))

theorem pair (hb : Splits F b) (hm : Flow.Maximal T F) :
    (∀ i j, (fullSource b).bar.bracket (-1) (-1) (z b i) (z b j) = 0) ∧
    (∀ (j : T) (i : I), (fullSource b).bar.bracket 0 (-1)
      (v j.val hb (free_derivative hm.1 j.property)) (z b i) =
      if j.val=i then one b else 0) :=
  ⟨zz b,fun j => vz j.val hb (free_derivative hm.1 j.property)⟩

#print axioms zz
#print axioms vz
#print axioms pair
end Vector
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
end
