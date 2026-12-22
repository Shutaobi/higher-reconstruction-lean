import HigherReconstruction.ContactBarEndSigns
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-! Labelled permutation shuffle split by the actual first factor.
Multiplicity of a repeated generator and ordinary-to-divided
normalization are explicit. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.BarAdjacent

open Finset
universe u
variable {k : Type u} [Field k] {A W : Type u}

def deleteFirst {n : ℕ} (v : Fin (n+1) → A) (p : Fin (n+1)) : Fin n → A :=
  fun i => v (Equiv.swap 0 p i.succ)

theorem decompose_early {n : ℕ} (v : Fin (n+1) → A) (outer : A → (Fin n → A) → W)
    (p : Fin (n+1)) (σ : Equiv.Perm (Fin n)) :
    early v outer (Equiv.Perm.decomposeFin.symm (p,σ)) =
      outer (v p) (deleteFirst v p ∘ σ) := by
  simp only [early,Equiv.Perm.decomposeFin_symm_apply_zero,Equiv.Perm.decomposeFin_symm_apply_succ]
  rfl

variable [AddCommGroup W] [Module k W]

theorem sum_early_split {n : ℕ} (v : Fin (n+1) → A) (outer : A → (Fin n → A) → W) :
    (∑ σ : Equiv.Perm (Fin (n+1)), early v outer σ) =
      ∑ p : Fin (n+1), ∑ σ : Equiv.Perm (Fin n), outer (v p) (deleteFirst v p ∘ σ) := by
  rw [← Equiv.sum_comp Equiv.Perm.decomposeFin.symm (early v outer),Fintype.sum_prod_type]
  simp only [decompose_early]

theorem outer_split {n : ℕ} (d : Fin (n+1) → ℤ) (v : Fin (n+1) → A)
    (once : ∀ a b, a ≠ b → Odd (d a) ∨ Odd (d b))
    (left right : A → (Fin n → A) → W) :
    ∑ σ : Equiv.Perm (Fin (n+1)),
      (early v left σ -
        OddLaurent.parity k ((d (σ (Fin.last n))-1)*(∑ j : Fin n, (d (σ j.castSucc)-1))) • late v right σ)
    = ∑ p : Fin (n+1), ∑ σ : Equiv.Perm (Fin n),
      (left (v p) (deleteFirst v p ∘ σ) - right (v p) (deleteFirst v p ∘ σ)) := by
  rw [exact_outer_terms d v once, sum_sub_distrib,sum_early_split,sum_early_split]
  simp only [sum_sub_distrib]

variable {J : Type u} [Fintype J] [DecidableEq J] [CharZero k]

def divisor (m : J → ℕ) : k := ∏ j : J, (Nat.factorial (m j):k)

omit [DecidableEq J] in
@[simp] theorem divisor_ne_zero (m : J → ℕ) : divisor (k:=k) m ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun j _ => Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m j))

theorem repeated_first_factor (m : J → ℕ) (i : J) (hi : 0 < m i) :
    (m i:k) * (divisor (k:=k) m)⁻¹ =
      (divisor (k:=k) (Function.update m i (m i-1)))⁻¹ := by
  have h : divisor (k:=k) m =
      (m i:k) * divisor (k:=k) (Function.update m i (m i-1)) := by
    unfold divisor
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    rw [Function.update_self]
    have hp : (∏ j ∈ univ.erase i, (Nat.factorial (m j):k)) =
        ∏ j ∈ univ.erase i, (Nat.factorial (Function.update m i (m i-1) j):k) := by
      apply prod_congr rfl
      intro j hj
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [← hp,← mul_assoc (m i:k)]
    congr 1
    have he : m i = (m i-1)+1 := by omega
    calc
      (Nat.factorial (m i):k) = ((m i-1+1).factorial:k) := congrArg (fun n : ℕ => (n.factorial:k)) he
      _ = _ := by rw [Nat.factorial_succ,Nat.cast_mul,← he]
  have him : (m i:k) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hi)
  rw [h,mul_inv_rev]
  field_simp

#print axioms sum_early_split
#print axioms outer_split
#print axioms repeated_first_factor
end HigherReconstruction.ContactFormal.BarAdjacent
