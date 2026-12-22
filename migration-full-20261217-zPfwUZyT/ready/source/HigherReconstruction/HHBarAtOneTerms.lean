import HigherReconstruction.HHBarFoldLinear
import HigherReconstruction.HHBarFoldParity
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
/-! Evaluate the right side of Smith (4) on any sequence of
actual matrices. All lists of more than two blocks vanish because
the target here is a dg endomorphism algebra. -/
open HigherReconstruction.Characteristic.Unfold.Smith (adjust)
open HigherReconstruction.BarTriangular (word_append word_nil)
open HigherReconstruction.BarVariation (taylor taylor_word linear_kill)
open HigherReconstruction.BarMarked (AtLeast atLeast_mul atLeast_letter atLeast_zero)

def localOp (b : I → P k I) : List (Plain k I) → Plain k I
  | [x] => differential b (sgn k I x)
  | [x,y] => x * sgn k I y
  | _ => 0

variable {A : Type*} (f : List A → Plain k I)

theorem proj_long (b : I → P k I) {x : Words k (Label k I)}
    (hx : x ∈ AtLeast k (Label k I) 3) :
    taylor (adjust g (raw b)) x = 0 := by
  refine linear_kill (taylor (adjust g (raw b))) (P:=fun w => 3 ≤ w.length) ?_ hx
  intro w hw
  match w with
  | [] | [_] | [_,_] => simp at hw
  | _::_::_::_ => simp [taylor_word,adjust,raw]

theorem proj_right (b : I → P k I) (w : List (List A)) :
    matrices k I (taylor (adjust g (raw b))
      (w.map (BarTriangular.letter ∘ coordinates f)).prod) = localOp b (w.map f) := by
  match w with
  | [] =>
    change matrices k I (taylor _ 1) = 0
    rw [← BarTriangular.word_nil,taylor_word,map_zero]
  | [v] =>
    simp only [List.map_singleton,List.prod_singleton,Function.comp_apply,right_one,
      coordinates,LinearEquiv.apply_symm_apply,localOp]
  | [u,v] =>
    simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
      Function.comp_apply,right_two,coordinates,LinearEquiv.apply_symm_apply,localOp]
  | u::v::w::t =>
    rw [proj_long,map_zero]
    · rfl
    · simp only [List.map_cons,List.prod_cons,Function.comp_apply]
      exact atLeast_mul (atLeast_letter _) (atLeast_mul (atLeast_letter _)
        (atLeast_mul (atLeast_letter _) (atLeast_zero _)))

#print axioms proj_long
#print axioms proj_right
end KoszulModel
end HExt
end HigherReconstruction.Characteristic.K
