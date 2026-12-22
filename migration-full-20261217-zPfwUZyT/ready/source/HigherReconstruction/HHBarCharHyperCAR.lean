import HigherReconstruction.HHBarCharHyperPair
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

variable {z : ordinary k I}

def Anti (x y : ordinary k I) : Prop := x*y + y*x = 0

theorem Anti.show_eq (h : Anti x y) : x*y + y*x = 0 := h

theorem Anti.sym (h : Anti x y) : Anti y x := (add_comm _ _).trans h

theorem Anti.scalar (h : Anti x y) (r : Target k I) : Anti (r • x) y := by
  rw [Anti,smul_mul_assoc,mul_smul_comm,← smul_add,h.show_eq,smul_zero]

theorem Anti.minus (h : Anti x y) : Anti (-x) y := by
  rw [Anti,Point.negmul,Point.mulneg,← neg_add,h.show_eq,neg_zero]

theorem Anti.sub (h : Anti x z) (e : Anti y z) : Anti (x-y) z := by
  rw [Anti,sub_mul,mul_sub,sub_add_sub_comm,h.show_eq,e.show_eq,sub_zero]

theorem Anti.product (h : Anti x z) (e : Anti y z) : x*y*z=z*(x*y) := by
  rw [mul_assoc,eq_neg_of_add_eq_zero_left e,Point.mulneg,← mul_assoc,
    eq_neg_of_add_eq_zero_left h,Point.negmul,neg_neg,mul_assoc]

theorem anti_cr (h : a ≠ r) :
    Anti (c (P k I) a) (rise k r) := by
  have e := distinct_rise (k:=k) h
  rw [cut,delta_apply,rise,parity_wedge,Point.negmul,sub_neg_eq_add] at e
  exact e

theorem anti_cc (k : Type*) [Field k] (a r : I) :
    Anti (c (P k I) a) (c (P k I) r) := contract_anticommutes _ _

theorem anti_rr (k : Type*) [Field k] (a r : I) :
    Anti (rise k a) (rise k r) := wedge_anticommutes _ _

theorem anti12_12 (h : a ≠ t) (h' : s ≠ r) : Anti (e₁₂ k a r) (e₁₂ k s t) := by
  apply Anti.sub
  · exact (Anti.sub (anti_cc _ _ _) ((anti_cr h).sym.scalar _)).sym
  · exact ((Anti.sub (anti_cr h') ((anti_rr _ _ _).scalar _)).sym.scalar _)

theorem anti12_21 (a : I) (h : t ≠ r) : Anti (e₁₂ k a r) (e₂₁ k t) := by
  exact ((Anti.sub (anti_cc _ _ _) ((anti_cr h).sym.scalar _)).sym.minus.scalar _).sym

theorem anti21_21 (k : Type*) [Field k] (r t : I) : Anti (e₂₁ k r) (e₂₁ k t) :=
  ((anti_cc _ _ _).minus.scalar _).sym.minus.scalar _ |>.sym

theorem nil₁₂ (h : a ≠ r) : e₁₂ k a r * e₁₂ k a r = 0 := by
  have e := (anti_cr (k:=k) h).sym.scalar (uPow k I 1)
  have l : (uPow k I 1 • rise k r)*(uPow k I 1 • rise k r) = 0 := by
    rw [smul_mul_assoc,mul_smul_comm,rise,wedge_sq,smul_zero,smul_zero]
  rw [e₁₂,sub_mul,mul_sub,mul_sub,l,sub_zero,eq_neg_of_add_eq_zero_left e,
    c,contract_sq]
  abel

theorem nil₂₁ (k : Type*) [Field k] (r : I) : e₂₁ k r * e₂₁ k r = 0 := by
  rw [e₂₁,smul_mul_assoc,mul_smul_comm,Point.negmul,Point.mulneg,neg_neg,c,
    contract_sq,smul_zero,smul_zero]

#print axioms anti12_12
#print axioms anti12_21
#print axioms nil₁₂


end Hyper
end Axis
end HigherReconstruction.Characteristic.K
