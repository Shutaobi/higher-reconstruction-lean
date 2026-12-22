import HigherReconstruction.ContactHKRShuffleLabels
import HigherReconstruction.HHBarMonoBasis

/-! Literal unit-period and exterior-generator comparison cells.
The period tag may occur at most once; exterior tags may repeat.
This file checks the cyclic signed evaluation; the unrotated bimodule
differential requires the prefix sign in ContactHKRRightPrefix. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR
open Finset HigherReconstruction.ContactFormal.NormalizedBar
open HigherReconstruction.ContactFormal.BarAdjacent
open HigherReconstruction.ContactFormal.OddLaurent
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.FormalDiagonalHessian

variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]

def axis (k : Type) [Field k] : Option I → Exterior k I
  | none => algebraMap (Periodic k) _ (period k 1)
  | some i => theta k i

def axisDegree : Option I → ℤ
  | none => 2
  | some _ => 1

omit [CharZero k] [Fintype I] in
theorem axis_swap (a b : Option I) :
    axis k b * axis k a = parity k (axisDegree a * axisDegree b) • (axis k a * axis k b) := by
  cases a <;> cases b
  · norm_num [axisDegree,parity,zpow_ofNat]
  · rename_i j
    have h : Commute (axis k (none : Option I)) (axis k (some j)) := Algebra.commutes _ _
    norm_num [axisDegree,parity,zpow_ofNat]
    exact h.eq.symm
  · rename_i i
    have h : Commute (axis k (none : Option I)) (axis k (some i)) := Algebra.commutes _ _
    norm_num [axisDegree,parity,zpow_ofNat]
    exact h.eq
  · rename_i i j
    have h := eq_neg_of_add_eq_zero_right
      (ExteriorAlgebra.ι_add_mul_swap (R:=Periodic k)
        (Pi.single i 1 : I → Periodic k) (Pi.single j 1 : I → Periodic k))
    simpa [axis,theta,axisDegree,parity] using h

omit [Fintype I] [DecidableEq I] in
theorem axis_once {n : ℕ} (word : Fin (n+1) → Option I)
    (h : ∀ a b, word a = none → word b = none → a = b) :
    ∀ a b, a ≠ b → Odd (axisDegree (word a)) ∨ Odd (axisDegree (word b)) := by
  intro a b ne
  cases ha : word a with
  | some i => exact Or.inl ⟨0,rfl⟩
  | none =>
    cases hb : word b with
    | some j => exact Or.inr ⟨0,rfl⟩
    | none => exact False.elim (ne (h a b ha hb))

theorem cyclic_even_boundary {n : ℕ} (word : Fin (n+1) → Option I)
    (h : ∀ a b, word a = none → word b = none → a = b) :
    (divisor (k:=k) (countColor word))⁻¹ •
      (∑ σ : Equiv.Perm (Fin (n+1)),
        evalBoundary ((axisDegree (I:=I)) ∘ word) (axis k) word σ) =
      (∑ c : Option I, weightedRest (k:=k) word (leftFace (k:=k) (axis k)) c) -
      (∑ c : Option I, weightedRest (k:=k) word (rightFace (k:=k) (axis k)) c) :=
  eval_divided_boundary _ _ _ (fun a b _ => axis_swap (word a) (word b)) (axis_once word h)

#print axioms axis_swap
#print axioms cyclic_even_boundary
end HigherReconstruction.ContactFormal.HKR
