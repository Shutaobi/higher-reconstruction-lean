import HigherReconstruction.HHBarSmithLeadGauge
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

/-! The conjugation from Smith Prop. 3.5 is degree zero and intertwines
the two specified differentials. Check its action on both Taylor vertices,
including the right suspension signs, before using any quasi-isomorphism. -/
open KoszulModel
namespace Tail
local notation "gradeOp" => CompletedDiagonalOperators.parity
variable (c : (Plain k I)ˣ) {b : I → MvPowerSeries I k} {D : Plain k I}

def conjugate : Plain k I →ₗ[k] Plain k I where
  toFun x := c.val * x * (c⁻¹).val
  map_add' x y := by rw [mul_add,add_mul]
  map_smul' a x := by rw [RingHom.id_apply,scale_r,scale_l]

theorem conjugate_mul (x y : Plain k I) :
    conjugate c (x*y) = conjugate c x * conjugate c y := by
  change c.val * (x*y) * (c⁻¹).val =
    (c.val * x * (c⁻¹).val) * (c.val * y * (c⁻¹).val)
  simp only [mul_assoc,Units.inv_mul_cancel_left]

theorem fixed_inverse (e : gradeOp c.val = c.val) :
    gradeOp (c⁻¹).val = (c⁻¹).val := by
  have r := congrArg (fun x : Plain k I => gradeOp x) c.mul_inv
  change gradeOp (c.val * (c⁻¹).val) = gradeOp (1:Plain k I) at r
  rw [map_mul,e,map_one] at r
  calc
    _ = (c⁻¹).val * (c.val * gradeOp (c⁻¹).val) := (Units.inv_mul_cancel_left c _).symm
    _ = _ := by rw [r,mul_one]

theorem conjugate_sign (e : gradeOp c.val = c.val) (x : Plain k I) :
    conjugate c (gradeOp x) = gradeOp (conjugate c x) := by
  change c.val * gradeOp x * (c⁻¹).val = gradeOp (c.val * x * (c⁻¹).val)
  rw [map_mul,map_mul,e,fixed_inverse c e]

theorem conjugate_delta (e : gradeOp c.val = c.val) (h : c.val * D = smithD b * c.val)
    (x : Plain k I) :
    conjugate c (CompletedDiagonalOperators.delta D x) =
      differential b (conjugate c x) := by
  have q : conjugate c D = smithD b := by
    change c.val * D * (c⁻¹).val = _
    rw [h,mul_assoc,Units.mul_inv,mul_one]
  rw [CompletedDiagonalOperators.delta_apply,map_sub,conjugate_mul,conjugate_mul,
    conjugate_sign c e,q]
  rfl

def vertex (D : Plain k I) : List (Plain k I) → Plain k I
  | [x] => CompletedDiagonalOperators.delta D (gradeOp x)
  | [x,y] => x * parity y
  | _ => 0

theorem conjugate_vertex (e : gradeOp c.val = c.val) (h : c.val * D = smithD b * c.val)
    (v : List (Plain k I)) :
    conjugate c (vertex D v) = localOp b (v.map (conjugate c)) := by
  match v with
  | [] => exact map_zero _
  | [x] =>
    rw [vertex,conjugate_delta c e h,conjugate_sign c e]; rfl
  | [x,y] =>
    rw [vertex,conjugate_mul,conjugate_sign c e]; rfl
  | _::_::_::_ => exact map_zero _

end Tail

#print axioms Tail.conjugate_mul
#print axioms Tail.conjugate_delta
#print axioms Tail.conjugate_vertex
end Monomial
end Unary
end HExt
end HigherReconstruction.Characteristic.K
