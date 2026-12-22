import HigherReconstruction.HHBarMonoNode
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

/-! The two local comparisons respect **their own** periods. This is
proved, not imported as part of the parity comparison. It says nothing about
the middle isomorphism between minimal models of different point algebras. -/

namespace Node
variable (M : Node k I)

theorem preserve_one : M.arrow false [(M.src.u,0)] =
    Finsupp.single (M.tgt.u,0) 1 := by
  have H := M.even.basis M.src.evenFrame.u
  rw [M.src.evenFrame.one, show M.even.f₁.e 1 = 1 from map_one M.even.f₁.ring] at H
  apply M.tgt.evenFrame.decode.injective
  change M.tgt.evenFrame.decode (M.arrow false [M.src.evenFrame.u]) =
    M.tgt.evenFrame.decode (Finsupp.single M.tgt.evenFrame.u 1)
  rw [← H, M.tgt.evenFrame.decode_single, M.tgt.evenFrame.one]

theorem parity_unit : M.f [M.src.u] = Finsupp.single M.tgt.u 1 := by
  have h := congrArg Unfold.forget M.preserve_one
  rw [arrow, forget_lift, cross_one, sign_zero, one_smul, forget_single] at h
  exact h

theorem shifted_unit (d : Bool) (i : ℤ) :
    M.arrow d [(M.src.u,i)] = Finsupp.single (M.tgt.u,i) 1 := by
  rw [arrow, Unfold.lift, cross_one, sign_zero, one_smul, List.map_cons,
    List.map_nil, M.parity_unit, Unfold.move_single]
  have t : (BarTriangular.degree (Unfold.wt d M.src.g) [(M.src.u,i)] + 0 -
      M.tgt.g M.tgt.u)/step d = i := by
    cases d <;> simp only [BarTriangular.degree, Unfold.wt, step, M.src.unit_grade, M.tgt.unit_grade,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> omega
  rw [t]

theorem local_period : M.even.f₁.e (U k I) = U k I := by
  have e (P : Palette k I) : P.evenFrame.basis (P.u,1) = U k I := P.basic_eq _
  conv_lhs => rw [← e M.src]
  rw [M.even.basis (M.src.u,1), M.shifted_unit,
    M.tgt.evenFrame.decode_single, e M.tgt]

theorem local_q : M.odd.f₁.e (Clifford.Q k I) = Clifford.Q k I := by
  have e (P : Palette k I) : P.oddFrame.basis (P.u,1) = Clifford.Q k I := by
    change P.odd (P.u,1) = _
    rw [P.odd_eq]
    change side (2*0+1) P.u.val = _
    rw [side_odd, show period k 0=1 from rfl, one_smul]
    rfl
  conv_lhs => rw [← e M.src]
  rw [M.odd.basis (M.src.u,1), M.shifted_unit,
    M.tgt.oddFrame.decode_single, e M.tgt]

end Node
#print axioms Node.preserve_one
#print axioms Node.local_period
#print axioms Node.local_q
end Monomial
end Unary
end HExt
end HigherReconstruction.Characteristic.K
