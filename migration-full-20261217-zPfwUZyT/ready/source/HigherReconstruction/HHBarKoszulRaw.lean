import HigherReconstruction.HHBarKoszulSlice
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
/-! Raw parity Koszul coefficients: +d and the left suspended product,
with the period reduced back to representatives after every operation. -/

variable (b : I → P k I)
def rep (a : Label k I) : ordinary k I := read k I (g a+1) (Finsupp.single a 1)
theorem rep_wt (a : Label k I) : wt (g a+1) (rep a) := read_grade _ _

def b₁ (a : Label k I) := write (g a+1+1) (delta (D b) (rep a))
  (delta_wt b (rep_wt a))

def times (a c : Label k I) := write (g a+1+(g c+1)) (rep a * rep c)
  (degree.mul (rep_wt a) (rep_wt c))

def raw : List (Label k I) → Letters k (Label k I)
  | [a] => b₁ b a
  | [a,c] => koszulSign k (g a) • times a c
  | _ => 0

theorem raw_grade : Parity g g 1 (raw b) := by
  intro w
  match w with
  | [] => simp [raw]
  | [a] =>
    have e := write_grade (delta_wt b (rep_wt a))
    rw [add_sub_cancel_right] at e
    simpa only [BarTriangular.degree,List.map_singleton,List.sum_singleton,raw,b₁,Unfold.step]
      using Unfold.bucket_iff.mp e
  | [a,c] =>
    have e := write_grade (degree.mul (rep_wt a) (rep_wt c))
    rw [show g a+1+(g c+1)-1 = g a + g c + 1 by omega] at e
    have h := (Bucket k false g (g a+g c+1)).smul_mem (koszulSign k (g a)) e
    simpa only [BarTriangular.degree,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      add_zero,raw,times,Unfold.step] using Unfold.bucket_iff.mp h
  | _::_::_::_ => simp [raw]

def operations (d : Bool) := Unfold.lift d g g 1 (raw b)

theorem no_higher (d : Bool) (w : List (Label k I × ℤ)) (h : 2 < w.length) :
    operations b d w = 0 := by
  match w with
  | [] | [_] | [_,_] => simp at h
  | _::_::_::_ => simp [operations,Unfold.lift,raw]

#print axioms raw_grade
#print axioms no_higher
end KoszulModel
end HExt
end HigherReconstruction.Characteristic.K
