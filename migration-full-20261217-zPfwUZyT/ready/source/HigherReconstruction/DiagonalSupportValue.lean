import HigherReconstruction.DiagonalSupportShear
import HigherReconstruction.DiagonalEnhancementSupports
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
open FormalCoordinateErasure FormalSeriesPartial

open DiagonalPowerBoxes PointRecovery PointRecovery.Morita Hyper
open Characteristic.Upper (op Ar Endk)
open ExteriorCoordinates
open Polys
namespace Concrete
open Family
open HigherReconstruction.Characteristic.Envelope (Twist)
open HigherReconstruction.Characteristic.Envelope.Twist (Perturb)
variable [CharZero k] (hb : Splits F b) (M : Omission T b) (t : k)
    {u v : End k I} {S : Finset I} (h : S ⊆ T)
    {a d : k → ordinary k I}
set_option maxRecDepth 4500


variable (Y : Twist (base M h))

theorem grade_value {n : ℤ} (ha : a ∈ (base M h).gr n) : wt n (a t) :=
  (ha.2 t).1

theorem at_closed {n : ℤ} (ha : a ∈ (base M h).gr n) (da : (base M h).d a = 0) :
    D b * a t = DiagonalWeights.twist n (a t) * D b := by
  have H := congrFun da t
  rw [base_d,delta_apply,parity_twist n _ (grade_value M t h ha)] at H
  exact sub_eq_zero.mp H

include hb in
theorem square :
    (D b + Y.w t)*(D b + Y.w t) = CompletedDiagonalOperators.scalar (curvature F) := by
  have A := congrFun Y.mc t
  rw [Pi.add_apply,Pi.mul_apply,base_d,delta_apply,parity_twist 1 _ (grade_value M t h Y.grade),
    DiagonalWeights.twist,if_neg (by decide),Point.negmul,sub_neg_eq_add] at A
  rw [add_mul,mul_add,mul_add]
  have h₀ : D b * D b = CompletedDiagonalOperators.scalar (curvature F) := D_square b hb
  rw [h₀]
  change D b * Y.w t + Y.w t * D b + Y.w t * Y.w t = 0 at A
  rw [add_assoc,← add_assoc (D b * Y.w t),A,add_zero]

def atParam : Differential F where
  op := D b + Y.w t
  grade := degree.add (D_degree b) (grade_value M t h Y.grade)
  square := square hb M t h Y

omit [CharZero k] [DecidableEq I] in
theorem same (P Q : Differential F) (e : P.op = Q.op) : P=Q := by
  cases P
  cases Q
  dsimp only at e
  cases e
  rfl

#print axioms at_closed
#print axioms atParam
end Concrete
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
end
