import HigherReconstruction.HHBarSmithTailConjugate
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

/-! Smith Lemma 3.3 and Prop. 3.5, kept independent: a signed Taylor
identity into the twisted source endomorphisms is transported along an
even closed conjugating element, with no filtration input needed here. -/
namespace Tail
open KoszulModel
open HigherReconstruction.Characteristic.Unfold.Smith (suffixAt)
variable {A : Type*} {f : List A → Plain k I} {D : Plain k I}
  {b : I → MvPowerSeries I k} {g : A → ℤ} {μ : List A → Letters k A}

structure Native (g : A → ℤ) (μ : List A → Letters k A) (D : Plain k I)
    (f : List A → Plain k I) : Prop where
  empty : f [] = 0
  homogeneous : ∀ w, CompletedDiagonalOperators.parity (f w) = koszulSign k (degree g w+1) • f w
  chain : ∀ w, ((insertionSites w).map fun p => evaluate f (suffixAt g μ p)).sum =
    ((cuts w).map fun p => vertex D (p.map f)).sum

structure Gauge (b : I → MvPowerSeries I k) (D : Plain k I) where
  c : (Plain k I)ˣ
  even : CompletedDiagonalOperators.parity c.val = c.val
  intertwine : c.val * D = smithD b * c.val

namespace Gauge
variable (u : Gauge b D)

theorem evaluation (f : List A → Plain k I) (x : Words k A) :
    conjugate u.c (evaluate f x) = evaluate ((conjugate u.c) ∘ f) x := by
  induction x using HigherReconstruction.Characteristic.DiagonalBar.word_ind with
  | zero => simp
  | add _ _ a b => rw [map_add,map_add,a,b,map_add]
  | smul _ _ a => rw [map_smul,map_smul,a,map_smul]
  | basis w => rw [evaluate_word,evaluate_word]; rfl

theorem signed (a : Native g μ D f) : MatrixEq4 b g μ (conjugate u.c ∘ f) := by
  intro w
  have e := congrArg (conjugate u.c) (a.chain w)
  simp only [map_list_sum,List.map_map,Function.comp_def,u.evaluation,
    conjugate_vertex u.c u.even u.intertwine] at e
  exact e

def direct (a : Native g μ D f) : Direct b g μ where
  F := conjugate u.c ∘ f
  zero := by rw [Function.comp_apply,a.empty,map_zero]
  grade w := by
    rw [Function.comp_apply,← conjugate_sign u.c u.even,a.homogeneous,map_smul,
      twist_sign (k:=k)]
  signed := u.signed a

theorem check (a : Native g μ D f) (w : List A) :
    (u.direct a).F w = u.c.val * f w * (u.c⁻¹).val := rfl
end Gauge
end Tail

#print axioms Tail.Gauge.signed
#print axioms Tail.Gauge.direct
#print axioms Tail.Gauge.check
end Monomial
end Unary
end HExt
end HigherReconstruction.Characteristic.K
