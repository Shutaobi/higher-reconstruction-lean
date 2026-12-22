import HigherReconstruction.OddRoofFlowSeries
/-! The *full* Taylor equations. This is the corestriction of the
filtered symmetric-coalgebra chain equation (Dolgushev–Rogers
arXiv:1407.6735, (1.10), (2.6)); both dg Lie algebras have only
unary and binary operations and the source unary operation vanishes.
No curvature, gauge, or component implication is part of the data. -/
noncomputable section
namespace HigherReconstruction.OddRoof
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Clifford
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
variable {k I : Type} [Field k] [Fintype I] [DecidableEq I]
set_option maxHeartbeats 800000

namespace Taylor
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.Characteristic.DiagonalBar
namespace Prism
open Characteristic
open Twist (Fn boundary)
open scoped TensorProduct
namespace LaurentRoof

namespace PolyComparison.Flow
open Finset
open DiscChart
variable {P : Palette k I} {o : Weight.Labels I} {W : ℕ}


variable {n : ℕ}

def part (x : Fin n → Letter k I) (s : Finset (Fin n)) : Word k I :=
  ((List.finRange n).filter (fun i => i ∈ s)).map x

def koszul (x : Fin n → Letter k I) (s : Finset (Fin n)) : k :=
  Weight.χ k (∑ i ∈ s, ∑ j ∈ sᶜ, if j < i then shift (x i) * shift (x j) else 0)

def combine (o : Weight.Labels I) (x y : Letter k I) : Letter k I :=
  (x.1+y.1,Weight.χ k (shift x) • Weight.br o x.1 y.1 x.2 y.2)

namespace Series
variable (T : Series P W) {a b : ℕ → LP k I} {x y : LP k I}
    {r s p : ℤ} {u v : Word k I}


/-- The incoming binary bracket is moved to first position. All
other letters retain their order. -/
def incoming (o : Weight.Labels I) (u v : Word k I) : Arrays P :=
  match u with
  | [x,y] => T.U (combine o x y :: v)
  | _ => 0

/-- Output-side shifted bracket. Both blocks carry the same
Taylor rule and the outside sum will be divided by two. -/
def outgoing (u v : Word k I) : Arrays P :=
  Weight.χ k (out u - 1) • br P .even (out u) (out v) (T.U u) (T.U v)

def first (p : ℤ) (x : LP k I) := T.U [(p,x)]

def Swap : Prop := ∀ (u v : Word k I) (x y : Letter k I), ∀ r : ℤ,
    Bound W r (u ++ x::y::v) →
    T.U (u ++ x::y::v) = Weight.χ k (shift x * shift y) • T.U (u ++ y::x::v)

variable [CharZero k]

def Equation (o : Weight.Labels I) : Prop :=
  ∀ {n : ℕ} (x : Fin n → Letter k I) (r : ℤ), Bound W r (List.ofFn x) →
    dAt P .even (out (List.ofFn x)) (T.U (List.ofFn x)) +
      (2:k)⁻¹ • (∑ s : Finset (Fin n), koszul x s • T.outgoing (part x s) (part x sᶜ)) =
      ∑ s : Finset (Fin n), koszul x s • T.incoming o (part x s) (part x sᶜ)

structure DG (o : Weight.Labels I) : Prop where
  symmetric : T.Swap
  commutes : T.Equation o

omit [CharZero k] in
theorem first_weight (e : 1 ≤ r) (h : x ∈ Weight.space k I W p r) :
    T.first p x ∈ tail P .even (W:ℤ) r p := by
  have h' := T.estimate (Bound.one h e)
  rwa [out_one] at h'

omit [CharZero k] in
theorem first_restrict (p : ℤ) :
    ∃ f : LP k I →ₗ[k] Arrays P, ∀ x ∈ Weight.Pos k I W p, f x = T.first p x :=
  T.slot [] [] p

#print axioms first_weight
#print axioms first_restrict
#print axioms Equation
#print axioms DG
end Series
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
