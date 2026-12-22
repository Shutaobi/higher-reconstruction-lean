import HigherReconstruction.HHBarSmithAdicOrder
import HigherReconstruction.HHBarSmithAdicWedge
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


open Axis Axis.Residual DiagonalEnriched
open HigherReconstruction.BarCoderivation (koszulSign)
open HigherReconstruction.BarTriangular (Letters Words word expand)
open HigherReconstruction.HHBarMap (unary unary_single)
open HigherReconstruction.Characteristic.Unfold (Parity Fiber Bucket)
namespace KoszulModel
variable {d : Bool} {x y : ordinary k I}
set_option maxRecDepth 3500
namespace SmithAdic
open scoped Classical
open SmithPi (reduce reduce_entry)
variable {t u v a : Plain k I} {m n p q : ℕ} {f g : P k I}
open HigherReconstruction.Characteristic.Point (negmul mulneg)
/-! Defect equation for two actual endomorphisms with the same
scalar square and the same linear part. -/
def defect (a t x : Plain k I) := a*x - x*t

structure Starts (F : P k I) (t : Plain k I) : Prop where
  odd : parity t = -t
  square : t*t = CompletedDiagonalOperators.scalar F
  order : High 1 t
  first : cut 1 t = L k I

theorem defect_sub (a t x y : Plain k I) :
    defect a t (x-y) = defect a t x - defect a t y := by
  simp only [defect,mul_sub,sub_mul]
  abel

namespace Starts
variable (ha : Starts F a) (ht : Starts F t)
include ha ht

theorem initial : High 2 (defect a t 1) := by
  rw [defect,mul_one,one_mul]
  apply (ha.order.sub ht.order).step
  rw [map_sub,ha.first,ht.first,sub_self]

theorem defect_odd (hx : parity u = u) : parity (defect a t u) = -defect a t u := by
  rw [defect,map_sub,map_mul,map_mul,hx,ha.odd,ht.odd,negmul,mulneg]
  abel

theorem identity (x : Plain k I) : a * defect a t x + defect a t x * t = 0 := by
  rw [defect,mul_sub,sub_mul,← mul_assoc,← mul_assoc,ha.square,mul_assoc x t t,ht.square,
    CompletedDiagonalOperators.scalar,Algebra.commutes]
  abel

theorem at_order (h : High n u) : High (1+n) (defect a t u) :=
  (ha.order.mul h).sub ((h.mul ht.order).mono (by omega))

theorem face (h : High n u) :
    cut (1+n) (defect a t u) = L k I * cut n u - cut n u * L k I := by
  rw [defect,map_sub,ha.order.product h,add_comm 1 n,h.product ht.order,ha.first,ht.first]

theorem closes (h : High n (defect a t u)) (e : parity u = u) :
    differential (0:I → P k I) (cut n (defect a t u)) = 0 := by
  have p := congrArg (cut (1+n)) (identity ha ht u)
  rw [map_add,map_zero,ha.order.product h,add_comm 1 n,h.product ht.order,ha.first,ht.first] at p
  change delta (L k I) (cut n (defect a t u)) = 0
  rw [CompletedDiagonalOperators.delta_apply,← cut_parity,defect_odd ha ht e,map_neg,
    negmul,sub_neg_eq_add,p]
end Starts
#print axioms Starts.identity
#print axioms Starts.closes
end SmithAdic
end KoszulModel
end HExt
end HigherReconstruction.Characteristic.K
