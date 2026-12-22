import HigherReconstruction.HHBarCFStars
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

namespace Graph.Angular
universe z δ
variable {K : Type z} [Field K] {T : Palette k I} {j : ℕ}
open scoped Classical
/-! A common, coefficient-independent angular family. No CF claim
is made for arbitrary choices of this structure; A4 below is separately
required for the chosen integrated, normalized coefficients. -/
structure Family (K : Type z) [Field K] (T : Palette k I) where
  twist : Star.Twists T
  rows : ℕ → List (Term K T)
  arity : ∀ j G, G ∈ rows j → G.graph.shape.external.length = j

namespace Family
variable (D : Family K T)
def angular (h : P k I) (j : ℕ) : List (Data K T) :=
  (D.rows j).map (fun G => G.atSeries h)
def raw (h : P k I) := network (D.angular h)
def actual (h : P k I) := Star.network D.twist h (D.raw h)

theorem rest (h : P k I) (j : ℕ) :
    Star.rest ((D.raw h).terms j) = (D.raw h).terms j := by
  apply List.filter_eq_self.mpr
  intro t ht
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp ht
  obtain ⟨G,_,rfl⟩ := List.mem_map.mp hd
  simpa [Term.atSeries,Data.asTerm] using G.multiple

def high (j : ℕ) (w : List T.S) (b : T.S) : Poly k I :=
  ((D.rows j).map (fun G => G.poly w b)).sum

theorem high_eval (h : P k I) (j : ℕ) (w : List T.S) (b : T.S) :
    MvPolynomial.aeval (specialize h) (D.high j w b) =
      correction ((D.raw h).terms j) w b := by
  rw [high,map_list_sum,correction,sum_at]
  simp only [raw,network,angular,List.map_map,Function.comp_def,Term.evaluate]

def higher (j : ℕ) (w : List T.S) (b : T.S) : Poly k I :=
  if hj : 3 ≤ j then starSum D.twist hj w b + D.high j w b else 0

theorem higher_eval (h : P k I) (j : ℕ) (w : List T.S) (b : T.S) :
    MvPolynomial.aeval (specialize h) (D.higher j w b) =
      correction ((D.actual h).terms j) w b := by
  simp only [higher,actual,Star.network]
  by_cases e : 3 ≤ j
  · rw [dif_pos e,dif_pos e,map_add,star_sum,high_eval,rest]
    simp only [correction,List.map_append,List.sum_append,Finsupp.add_apply]
  · rw [dif_neg e,dif_neg e,map_zero]
    rfl

def symbol (w : List T.S) (b : T.S) : Poly k I :=
  match w with
  | [a,c] => MvPolynomial.C ((koszulSign k (T.g a) • T.times a c) b) + D.higher 2 [a,c] b
  | _ => D.higher w.length w b

theorem evaluation (h : P k I) (w : List T.S) (b : T.S) :
    MvPolynomial.aeval (specialize h) (D.symbol w b) = (D.actual h).m w b := by
  match w with
  | [a,c] =>
    rw [symbol,map_add,MvPolynomial.aeval_C,higher_eval,Network.m,Finsupp.add_apply]
    rfl
  | [] | [_] | _::_::_::_ => exact D.higher_eval h _ _ _

end Family
end Graph.Angular
#print axioms Graph.Angular.Family.higher_eval
#print axioms Graph.Angular.Family.evaluation
end Monomial
end Unary
end HExt
end HigherReconstruction.Characteristic.K
