import HigherReconstruction.ContactBarAdjacent
import Mathlib.Logic.Equiv.Fin.Rotate

/-! Endpoint organization of the same permutation shuffle. The right
outer sign is trivial with at most one even unsuspended input. Rotating
labelled positions then strictly identifies the ordered remaining
word at the left and right comparisons. No fixed-degree coordinate
or infinite sum is used. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.BarAdjacent

open Finset HigherReconstruction.ContactFormal.OddLaurent
universe u
variable {k : Type u} [Field k]

def rotatePerm (n : ℕ) : Equiv.Perm (Equiv.Perm (Fin (n+1))) where
  toFun σ := (finRotate (n+1)).trans σ
  invFun σ := (finRotate (n+1)).symm.trans σ
  left_inv σ := by ext j; simp
  right_inv σ := by ext j; simp

@[simp] theorem rotate_last (n : ℕ) (σ : Equiv.Perm (Fin (n+1))) :
    rotatePerm n σ (Fin.last n) = σ 0 := by
  change σ (finRotate (n+1) (Fin.last n)) = _
  rw [finRotate_last]

@[simp] theorem rotate_cast (n : ℕ) (σ : Equiv.Perm (Fin (n+1))) (j : Fin n) :
    rotatePerm n σ j.castSucc = σ j.succ := by
  change σ (finRotate (n+1) ⟨j.val, j.isLt.trans (Nat.lt_succ_self _)⟩) = _
  rw [finRotate_of_lt j.isLt]
  rfl

theorem summing_even {J : Type u} (s : Finset J) (v : J → ℤ)
    (h : ∀ j ∈ s, Even (v j)) : Even (∑ j ∈ s, v j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [sum_insert hj]
    exact (h j (mem_insert_self _ _)).add (ih (fun i hi => h i (mem_insert_of_mem hi)))

theorem odd_susp (x : ℤ) (h : Odd x) : Even (x-1) := by
  obtain ⟨y,rfl⟩ := h
  exact ⟨y,by ring⟩

theorem right_sign_eq_one {n : ℕ} (p : Fin (n+1) → ℤ)
    (once : ∀ a b, a ≠ b → Odd (p a) ∨ Odd (p b)) :
    parity k ((p (Fin.last n)-1)*(∑ j : Fin n, (p j.castSucc - 1))) = 1 := by
  have he : Even ((p (Fin.last n)-1)*(∑ j : Fin n, (p j.castSucc - 1))) := by
    by_cases h : Odd (p (Fin.last n))
    · obtain ⟨x,hx⟩ := odd_susp _ h
      rw [hx]
      exact ⟨x*(∑ j : Fin n, (p j.castSucc - 1)),by ring⟩
    · have H (j : Fin n) : j.castSucc ≠ Fin.last n := by
        intro e
        have H := congrArg Fin.val e
        change j.val = n at H
        exact (ne_of_lt j.isLt) H
      have ep : Even (∑ j : Fin n, (p j.castSucc - 1)) :=
        summing_even (univ : Finset (Fin n)) (fun j => p j.castSucc-1)
          (fun j _ => odd_susp _ ((once (Fin.last n) j.castSucc (Ne.symm (H j))).resolve_left h))
      obtain ⟨x,hx⟩ := ep
      rw [hx]
      exact ⟨(p (Fin.last n)-1)*x,by ring⟩
  exact he.neg_one_zpow

variable {A W : Type u}

def early {n : ℕ} (v : Fin (n+1) → A) (left : A → (Fin n → A) → W)
    (σ : Equiv.Perm (Fin (n+1))) : W :=
  left (v (σ 0)) (fun j => v (σ j.succ))

def late {n : ℕ} (v : Fin (n+1) → A) (right : A → (Fin n → A) → W)
    (σ : Equiv.Perm (Fin (n+1))) : W :=
  right (v (σ (Fin.last n))) (fun j => v (σ j.castSucc))

theorem rotate_end {n : ℕ} (v : Fin (n+1) → A) (outer : A → (Fin n → A) → W)
    (σ : Equiv.Perm (Fin (n+1))) :
    late v outer (rotatePerm n σ) = early v outer σ := by
  simp [late,early]

variable [AddCommGroup W] [Module k W]

theorem sum_late_early {n : ℕ} (v : Fin (n+1) → A) (outer : A → (Fin n → A) → W) :
    (∑ σ : Equiv.Perm (Fin (n+1)), late v outer σ) =
      ∑ σ : Equiv.Perm (Fin (n+1)), early v outer σ := by
  simpa only [rotate_end] using (Equiv.sum_comp (rotatePerm n) (late v outer)).symm

theorem exact_outer_terms {n : ℕ} (d : Fin (n+1) → ℤ) (v : Fin (n+1) → A)
    (once : ∀ a b, a ≠ b → Odd (d a) ∨ Odd (d b))
    (left right : A → (Fin n → A) → W) :
    ∑ σ : Equiv.Perm (Fin (n+1)),
      (early v left σ -
        parity k ((d (σ (Fin.last n))-1)*(∑ j : Fin n, (d (σ j.castSucc) - 1))) • late v right σ)
    = ∑ σ : Equiv.Perm (Fin (n+1)), (early v left σ - early v right σ) := by
  have h (σ : Equiv.Perm (Fin (n+1))) :
      parity k ((d (σ (Fin.last n))-1)*(∑ j : Fin n, (d (σ j.castSucc) - 1))) = 1 :=
    right_sign_eq_one (d ∘ σ) (fun _ _ e => once _ _ (fun eq => e (σ.injective eq)))
  simp only [h,one_smul]
  simp only [sum_sub_distrib,sum_late_early]

#print axioms right_sign_eq_one
#print axioms exact_outer_terms
end HigherReconstruction.ContactFormal.BarAdjacent
