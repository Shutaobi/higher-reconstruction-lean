import HigherReconstruction.OddRoofPolyComparison
import HigherReconstruction.OddRoofPolyLie
/-! Positive homogeneous words for the even angular Taylor map.
All degrees written on letters are *unsuspended*; the symmetric
coalgebra uses the shifted degrees below. -/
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
variable [CharZero k] {P : Palette k I} {o : Weight.Labels I} {W : ℕ}


abbrev Letter (k I : Type) [Field k] := ℤ × LP k I
abbrev Word (k I : Type) [Field k] := List (Letter k I)
abbrev Rule (P : Palette k I) := Word k I → Arrays P

def shift (x : Letter k I) : ℤ := x.1-1
def out (u : Word k I) : ℤ := (u.map shift).sum + 1

omit [CharZero k] [Fintype I] [DecidableEq I] in
theorem out_nil : out ([] : Word k I) = 1 := by simp [out]
omit [CharZero k] [Fintype I] [DecidableEq I] in
theorem out_one (p : ℤ) (x : LP k I) : out [(p,x)] = p := by simp [out,shift]
omit [CharZero k] [Fintype I] [DecidableEq I] in
theorem out_next (u : Word k I) (x : LP k I) : out (u++[(1,x)]) = out u := by
  simp [out,shift]

inductive Bound (W : ℕ) : ℤ → Word k I → Prop where
  | empty : Bound W 0 []
  | snoc {r s p : ℤ} {u : Word k I} {v : LP k I} :
      Bound W r u → 1 ≤ s → v ∈ Weight.space k I W p s → Bound W (r+s) (u++[(p,v)])

variable {r s p : ℤ} {x y : LP k I} {u v : Word k I}

omit [CharZero k] [Fintype I] in
theorem Bound.one (h : x ∈ Weight.space k I W p r) (e : 1 ≤ r) :
    Bound W r [(p,x)] := by
  simpa using (Bound.empty (k:=k) (I:=I) (W:=W)).snoc e h

omit [CharZero k] [Fintype I] in
theorem Bound.nonneg (h : Bound W r u) : 0 ≤ r := by
  induction h <;> omega

omit [CharZero k] [Fintype I] in
theorem Bound.concat (hu : Bound W r u) (hv : Bound W s v) :
    Bound W (r+s) (u++v) := by
  induction hv with
  | empty => simpa using hu
  | snoc _ e h ih => simpa only [add_assoc,List.append_assoc] using ih.snoc e h

omit [CharZero k] [Fintype I] in
theorem Bound.again (hu : Bound W r u) (hx : x ∈ Weight.Pos k I W 1) :
    Bound W (r+1) (u++[(1,x)]) := hu.snoc le_rfl hx

omit [CharZero k] [Fintype I] in
theorem Bound.repeat (hx : x ∈ Weight.Pos k I W 1) (n : ℕ) :
    Bound W n (List.replicate n (1,x)) := by
  induction n with
  | zero => exact .empty
  | succ n ih =>
    rw [List.replicate_succ,Nat.cast_succ,add_comm]
    exact (Bound.one hx le_rfl).concat ih

omit [CharZero k] [Fintype I] [DecidableEq I] in
theorem out_repeat (x : LP k I) (n : ℕ) (u : Word k I) :
    out (u ++ List.replicate n (1,x)) = out u := by
  simp [out,shift]

/-- (2.10) is tested on arbitrary positive weights, not only on
a common diagonal or on scalar residuals. Linearity only prescribes
the restriction of the displayed map to the positive input space. -/
structure Series (P : Palette k I) (W : ℕ) where
  U : Rule P
  zero : U [] = 0
  estimate : ∀ {r : ℤ} {u : Word k I}, Bound W r u →
    U u ∈ tail P .even (W:ℤ) r (out u)
  slot : ∀ (u v : Word k I) (p : ℤ), ∃ f : LP k I →ₗ[k] Arrays P,
    ∀ x ∈ Weight.Pos k I W p, f x = U (u++(p,x)::v)

#print axioms out_one
#print axioms out_next
#print axioms Bound.one
#print axioms Bound.nonneg
#print axioms Bound.concat
#print axioms Bound.repeat
#print axioms out_repeat
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
