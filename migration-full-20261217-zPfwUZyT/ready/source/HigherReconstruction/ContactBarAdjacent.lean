import HigherReconstruction.ContactOddLaurentHom
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
import Mathlib.Data.Fintype.Perm

/-! Actual cancellation at a marked interior merge of the normalized
shuffle, with separate unswapped context and suspended left sign.
Positions are labelled even when displayed exterior generators repeat.
The result is a preparatory chain-map identity, not the full bar map. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.BarAdjacent

open Finset HigherReconstruction.ContactFormal.OddLaurent
universe u
variable {k : Type u} [Field k]

theorem parity_add (a b : ℤ) : parity k (a+b) = parity k a*parity k b := by
  unfold parity
  exact zpow_add₀ (by norm_num : (-1:k) ≠ 0) _ _

theorem merge_parity (a b p : ℤ) (h : Odd a ∨ Odd b) :
    parity k (p+b-1+a*b) = -parity k (p+a-1) := by
  have even : Even (b-1+a*b-a) := by
    rcases h with h|h
    · obtain ⟨r,rfl⟩ := h
      exact ⟨r*b+b-r-1, by ring⟩
    · obtain ⟨r,rfl⟩ := h
      exact ⟨r+a*r, by ring⟩
  have e : p+b-1+a*b = (p+a-1)+1+(b-1+a*b-a) := by ring
  rw [e,parity_add,parity_add]
  unfold parity
  rw [even.neg_one_zpow,zpow_one,mul_one,mul_neg_one]

variable {J A W : Type u} [DecidableEq J] [Ring A] [Algebra k A]
  [AddCommGroup W] [Module k W]

abbrev Outside (i j : J) := {s : J // s ≠ i ∧ s ≠ j}

def flip (i j : J) : Equiv.Perm (Equiv.Perm J) where
  toFun σ := (Equiv.swap i j).trans σ
  invFun σ := (Equiv.swap i j).trans σ
  left_inv σ := by ext t; simp
  right_inv σ := by ext t; simp

@[simp] theorem flip_left {i j : J} (σ : Equiv.Perm J) :
    flip i j σ i = σ j := by simp [flip]

@[simp] theorem flip_right {i j : J} (σ : Equiv.Perm J) :
    flip i j σ j = σ i := by simp [flip]

def outside (i j : J) (σ : Equiv.Perm J) : Outside i j → J := fun t => σ t.val

@[simp] theorem outside_flip {i j : J} (σ : Equiv.Perm J) :
    outside i j (flip i j σ) = outside i j σ := by
  funext t
  change σ (Equiv.swap i j t.val) = σ t.val
  rw [Equiv.swap_apply_of_ne_of_ne t.property.1 t.property.2]

def term (i j : J) (d : J → ℤ) (v : J → A)
    (prefWeight : (Outside i j → J) → ℤ)
    (slot : (Outside i j → J) → A →ₗ[k] W)
    (σ : Equiv.Perm J) : W :=
  let ctx := outside i j σ
  parity k (prefWeight ctx + d (σ i) - 1) • slot ctx (v (σ i) * v (σ j))

theorem opposite_terms {i j : J} (d : J → ℤ) (v : J → A)
    (prefWeight : (Outside i j → J) → ℤ) (slot : (Outside i j → J) → A →ₗ[k] W)
    (gradedSwap : ∀ x y : J, x ≠ y →
      v y * v x = parity k (d x*d y) • (v x * v y))
    (parityPair : ∀ x y : J, x ≠ y → Odd (d x) ∨ Odd (d y))
    (hij : i ≠ j) (σ : Equiv.Perm J) :
    term i j d v prefWeight slot (flip i j σ) = -term i j d v prefWeight slot σ := by
  have hn : σ i ≠ σ j := fun h => hij (σ.injective h)
  simp only [term, outside_flip, flip_left, flip_right]
  rw [gradedSwap _ _ hn,map_smul,smul_smul,← parity_add,
    merge_parity _ _ _ (parityPair _ _ hn),neg_smul]

variable [Fintype J]

theorem all_merges_zero [CharZero k] {i j : J} (d : J → ℤ) (v : J → A)
    (prefWeight : (Outside i j → J) → ℤ) (slot : (Outside i j → J) → A →ₗ[k] W)
    (gradedSwap : ∀ x y : J, x ≠ y →
      v y * v x = parity k (d x*d y) • (v x * v y))
    (parityPair : ∀ x y : J, x ≠ y → Odd (d x) ∨ Odd (d y))
    (hij : i ≠ j) : ∑ σ : Equiv.Perm J, term i j d v prefWeight slot σ = 0 := by
  let f := term i j d v prefWeight slot
  have h : ∑ σ : Equiv.Perm J, f σ = -∑ σ : Equiv.Perm J, f σ := by
    have hsum := Equiv.sum_comp (flip i j) f
    simpa only [opposite_terms d v prefWeight slot gradedSwap parityPair hij, sum_neg_distrib, f]
      using hsum.symm
  have e : (2:k) • (∑ σ : Equiv.Perm J, f σ) = 0 := by
    rw [two_smul]
    nth_rw 2 [h]
    exact add_neg_cancel _
  have h2 : (2:k) ≠ 0 := by norm_num
  exact (smul_eq_zero.mp e).resolve_left h2

variable {V : Type u} [AddCommGroup V] [Module k V]

theorem exterior_merges_zero [CharZero k] {i j : J} (v : J → V)
    (prefWeight : (Outside i j → J) → ℤ)
    (slot : (Outside i j → J) → ExteriorAlgebra k V →ₗ[k] W)
    (hij : i ≠ j) :
    ∑ σ : Equiv.Perm J, term i j (fun _ => 1) (ExteriorAlgebra.ι k ∘ v) prefWeight slot σ = 0 := by
  apply all_merges_zero _ _ _ _ ?_ ?_ hij
  · intro x y _
    have h : ExteriorAlgebra.ι k (v y) * ExteriorAlgebra.ι k (v x) =
      -(ExteriorAlgebra.ι k (v x) * ExteriorAlgebra.ι k (v y)) :=
      eq_neg_of_add_eq_zero_right (ExteriorAlgebra.ι_add_mul_swap (R:=k) (v x) (v y))
    simpa [parity,Function.comp_def] using h
  · exact fun _ _ _ => Or.inl (by decide)

#print axioms all_merges_zero
#print axioms exterior_merges_zero
end HigherReconstruction.ContactFormal.BarAdjacent
