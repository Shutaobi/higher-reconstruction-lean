import HigherReconstruction.HHBarRouteCarry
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

open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarDesuspension
  HigherReconstruction.HHBarMap HigherReconstruction.BarMarked
open HigherReconstruction.Characteristic.Unfold
namespace Monomial
variable [CharZero k]

/-! Read the unmarked period and Clifford scalars off the *actual conjugated*
Taylor array. We do not transport such scalars from the middle as an input.
The ring law used below is Taylor.multiply_basis on the conjugated comparison,
i.e. it follows from the arity-two bar equation and minimality at both ends. -/

theorem select_zero {P : Layers k X} {D : Weights P} (T : Frame D)
    (i : T.B) (hi : T.e i = 0) (z : Letters k T.B) (a : k)
    (e : T.decode z - a • T.basis i ∈ P.tail 1) : z i = a := by
  have h := T.coefficient e i (by omega)
  rw [map_sub, map_smul, Frame.decode, LinearEquiv.apply_symm_apply, Module.Basis.repr_self,
    Finsupp.sub_apply, Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one] at h
  exact sub_eq_zero.mp h

namespace Palette
variable (P : Palette k I)

theorem U_label : P.evenFrame.basis (P.u,1) = U k I := P.basic_eq _

theorem Q_label : P.oddFrame.basis (P.u,1) = Clifford.Q k I := by
  change P.odd (P.u,1) = _
  rw [P.odd_eq]
  change side (2*0+1) P.u.val = _
  rw [side_odd, show period k 0=1 from rfl, one_smul]
  rfl

theorem QQ_label : P.oddFrame.basis (P.u,2) = Clifford.base (U k I) := by
  change P.odd (P.u,2) = _
  rw [P.odd_eq]
  change side (2*1) P.u.val = _
  rw [side_even]
  rfl

end Palette

namespace Node
variable [Fintype J] [DecidableEq J] (M : Node k I) (N : Node k J)

/-- Coefficient on a translated vacuum, evaluated at the same exponent. -/
def coeff {d : Bool} (E : M.Middle N d) (i : ℤ) : k :=
  M.cmp N E [(M.src.u,i)] (N.src.u,i)

theorem even_scalar (E : M.Middle N false) :
    M.coeff N E 1 = (evenScalar (M.evenInput N E).even.toStrict).val := by
  have a := M.evenInput N E
  have h := a.even_bar.2.1
  apply select_zero N.src.evenFrame (N.src.u,1) N.src.size_unit
    (M.cmp N E [(M.src.u,1)])
  rw [← a.basis (M.src.u,1), M.src.U_label, N.src.U_label]
  exact even_nil.mp h

theorem square_actual (E : M.Middle N true) :
    N.src.oddFrame.decode (M.cmp N E [(M.src.u,2)]) =
      N.src.oddFrame.decode (M.cmp N E [(M.src.u,1)]) ^ 2 := by
  have a := M.oddInput N E
  rw [← a.basis (M.src.u,2), ← a.basis (M.src.u,1), M.src.QQ_label, M.src.Q_label,
    U, ← Clifford.square, pow_two]
  exact a.f₁.mul _ _

theorem signed_scalar (E : M.Middle N true) :
    M.coeff N E 1 = (lambda (M.oddInput N E).odd.toStrict).val ∧
    M.coeff N E 2 = (lambda (M.oddInput N E).odd.toStrict).val ^ 2 := by
  have a := M.oddInput N E
  have h := a.odd_bar
  constructor
  · apply select_zero N.src.oddFrame (N.src.u,1) N.src.size_unit
      (M.cmp N E [(M.src.u,1)])
    rw [← a.basis (M.src.u,1), M.src.Q_label, N.src.Q_label]
    exact odd_nil.mp h.2.1
  · apply select_zero N.src.oddFrame (N.src.u,2) N.src.size_unit
      (M.cmp N E [(M.src.u,2)])
    rw [← a.basis (M.src.u,2), M.src.QQ_label, N.src.QQ_label]
    exact odd_nil.mp h.2.2.1

theorem unmarked (E : M.Middle N true) :
    M.coeff N E 1 ≠ 0 ∧ M.coeff N E 2 = M.coeff N E 1 ^ 2 := by
  rw [(M.signed_scalar N E).1, (M.signed_scalar N E).2]
  exact ⟨Units.ne_zero _,rfl⟩

end Node

#print axioms Node.even_scalar
#print axioms Node.square_actual
#print axioms Node.signed_scalar
#print axioms Node.unmarked
end Monomial
end Unary
end HExt
end HigherReconstruction.Characteristic.K
