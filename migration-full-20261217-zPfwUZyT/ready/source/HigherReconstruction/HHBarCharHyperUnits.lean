import HigherReconstruction.HHBarCharHyperCAR
noncomputable section
namespace HigherReconstruction.Characteristic.K
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar DiagonalTower DiagonalOrdinary

universe u v w
variable {k : Type u} {I : Type v} {J : Type w} [Field k] [Fintype I] [DecidableEq I]
    {b : I → P k I}
open DiagonalRight DiagonalPhi DiagonalTensor DiagonalDGA DiagonalComparison
  DiagonalClasses DiagonalEnd DiagonalResidue DiagonalAction
open CompletedMixedCoordinates CorrectedCycleLifts CompletedDiagonalCliffordMap
variable {F : P k I} {n : ℤ}
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 125000
open CompletedDiagonalSymbol CompletedDiagonalEquiv EndDiagonalTwoSymbols CorrectedLiftProduct
  KoszulExteriorCone
variable {T : Finset I}
open FormalCoordinateErasure FormalSeriesPartial

open DiagonalRegularCoefficients
namespace Axis

variable {S U : Finset I} {i : I} {x y : ordinary k I} {p q : ℤ}

namespace Hyper
variable {a r s t : I}
set_option linter.unusedSectionVars false

theorem u_sign (k I : Type*) [Field k] (x y : ordinary k I) :
    (uPow k I 1 • x) * (uPow k I (-1) • y) = x*y := by
  rw [smul_mul_assoc,mul_smul_comm,smul_smul,u_cancel,one_smul]

theorem sign_u (k I : Type*) [Field k] (x y : ordinary k I) :
    (uPow k I (-1) • x) * (uPow k I 1 • y) = x*y := by
  rw [smul_mul_assoc,mul_smul_comm,smul_smul,mul_comm (uPow _ _ _),u_cancel,one_smul]

theorem complete (k : Type*) [Field k] (a r : I) : e₁₁ k a r + e₂₂ k a r = 1 := by
  have e : Anti (c (P k I) a) (e₂₁ k r) := ((anti_cc k r a).minus.scalar _).sym
  have A := eq_neg_of_add_eq_zero_left e
  rw [e₁₁,e₂₂,e₁₂,sub_mul,mul_sub,A,e₂₁,u_sign,sign_u,Point.mulneg,Point.negmul]
  have B := (Axis.pair k r).law
  rw [← B]
  abel

theorem pair (k : Type*) [Field k] (h : a ≠ r) : Car.Pair (e₁₂ k a r) (e₂₁ k r) where
  cOdd := by
    have e := (good12 k a (T:=∅) (Finset.notMem_empty r)).1
    rw [parity_twist 1 _ e]
    rfl
  aOdd := by
    rw [parity_twist (-1) _ (good21 k ∅ r).1]
    rfl
  aa := nil₂₁ _ _
  cc := nil₁₂ h
  law := complete _ _ _

theorem swapped (k : Type*) [Field k] (h : a ≠ r) : Car.Pair (e₂₁ k r) (e₁₂ k a r) where
  cOdd := (pair k h).aOdd
  aOdd := (pair k h).cOdd
  cc := (pair k h).aa
  aa := (pair k h).cc
  law := (add_comm _ _).trans (pair k h).law

def chooseE (k : Type*) [Field k] (i : Bool) (a r : I) :=
  if i then e₂₂ k a r else e₁₁ k a r

theorem idempotent (k : Type*) [Field k] (h : a ≠ r) (i : Bool) :
    chooseE k i a r * chooseE k i a r = chooseE k i a r := by
  cases i
  · change e₁₂ k a r * e₂₁ k r * (e₁₂ k a r * e₂₁ k r) = _
    rw [← mul_assoc,(pair k h).pc]
    rfl
  · change e₂₁ k r * e₁₂ k a r * (e₂₁ k r * e₁₂ k a r) = _
    rw [← mul_assoc,(swapped k h).pc]
    rfl

theorem orthogonal (k : Type*) [Field k] (h : a ≠ r) {i j : Bool} (e : i ≠ j) :
    chooseE k i a r * chooseE k j a r = 0 := by
  cases i <;> cases j <;> try contradiction
  · change e₁₂ k a r * e₂₁ k r * (e₂₁ k r * e₁₂ k a r) = _
    rw [mul_assoc,← mul_assoc (e₂₁ k r),nil₂₁,zero_mul,mul_zero]
  · change e₂₁ k r * e₁₂ k a r * (e₁₂ k a r * e₂₁ k r) = _
    rw [mul_assoc,← mul_assoc (e₁₂ k a r),nil₁₂ h,zero_mul,mul_zero]

#print axioms pair
#print axioms orthogonal
#print axioms idempotent

end Hyper
end Axis
end HigherReconstruction.Characteristic.K
