import HigherReconstruction.HHBarCharHExtUnaryAdic
noncomputable section
namespace HigherReconstruction.Characteristic.K
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar DiagonalTower DiagonalOrdinary
open DiagonalRight DiagonalPhi DiagonalTensor DiagonalDGA DiagonalComparison
  DiagonalClasses DiagonalEnd DiagonalResidue DiagonalAction
open CompletedMixedCoordinates CorrectedCycleLifts CompletedDiagonalCliffordMap
open CompletedDiagonalSymbol CompletedDiagonalEquiv EndDiagonalTwoSymbols CorrectedLiftProduct
  KoszulExteriorCone
open FormalCoordinateErasure FormalSeriesPartial DiagonalRegularCoefficients
open Axis.Hyper
namespace HExt

universe u v w
variable {k : Type u} {I : Type v} {J : Type w} [Field k] [Fintype I] [DecidableEq I]
    {b : I → P k I} {F : P k I} {n p q : ℤ}
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 125000
set_option linter.unusedSectionVars false
variable {R : Type*} [CommRing R]

open Intrinsic
namespace Unary
universe w'
variable {X Y : Type*} [Ring X] [Ring Y] [Module k X] [Module k Y]
    {a b c : ℕ} {x y z : X}
set_option linter.unusedSectionVars false
variable [CharZero k] [Fintype J] [DecidableEq J]

/-- The leading blocks above are precisely the ones read from the
unadjusted map on the Laurent quotient and on (N/N²)^1. -/
theorem even_congruences {F : Total k (Exterior k I) (Exterior k J)}
    (N : Normal (evenWeights k I) (evenWeights k J) F) :
    (∀ v, F.e (sectionOne v) - sectionOne (evenGL N.toStrict v) ∈
      Intrinsic.square k (Exterior k J)) ∧
    IsNilpotent (F.e (U k I) - (evenScalar N.toStrict).val • U k J) ∧
    (∀ a x, x ∈ powers k (Exterior k I) a →
      N.unary x - x ∈ powers k (Exterior k I) (a+1)) := by
  obtain ⟨f,_,u,_⟩ := even_formula N.toStrict
  refine ⟨?_,?_,?_⟩
  · intro v;rw [←f,even_second]
    exact N.linear (letters_order v)
  · rw [←u,even_nil]
    exact N.linear u_order
  · intro a x hx;rw [even_adic] at hx ⊢;exact N.raises hx

open Clifford

theorem odd_congruences {F : Total k (Clifford k I) (Clifford k J)}
    (N : Normal (oddWeights k I) (oddWeights k J) F) :
    (∀ v, F.e (base (sectionOne v)) - base (sectionOne (oddGL N.toStrict v)) ∈
      Intrinsic.square k (Clifford k J)) ∧
    IsNilpotent (F.e (Q k I) - (lambda N.toStrict).val • Q k J) ∧
    IsNilpotent (F.e (base (U k I)) - (lambda N.toStrict).val^2 • base (U k J)) ∧
    (∀ a x, x ∈ powers k (Clifford k I) a →
      N.unary x - x ∈ powers k (Clifford k I) (a+1)) := by
  obtain ⟨f,_,r,_,u,_⟩ := odd_formula N.toStrict
  refine ⟨?_,?_,?_,?_⟩
  · intro v;rw [←f,odd_second]
    exact N.linear (a:=1) (x:=base (sectionOne v)) ⟨letters_order v,Submodule.zero_mem _⟩
  · rw [←r,odd_nil]
    exact N.linear (a:=0) (x:=Q k I) ⟨Submodule.zero_mem _,in_exact []⟩
  · rw [←u,odd_nil]
    exact N.linear (a:=0) (x:=base (U k I)) ⟨u_order,Submodule.zero_mem _⟩
  · intro a x hx;rw [odd_adic] at hx ⊢;exact N.raises hx

#print axioms even_congruences
#print axioms odd_congruences
end Unary
end HExt
end HigherReconstruction.Characteristic.K
