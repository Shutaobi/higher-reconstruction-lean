import HigherReconstruction.ContactBarMultiplicity

/-! Normalized colored shuffle boundary on all labelled generator words.
This packages the independently checked interior cancellation,
endpoint rotation, color multiplicity and factorial normalization.
The outer and insertion maps are still supplied by the marked bar
representation, rather than asserting a complete bimodule resolution. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.BarAdjacent
open Finset HigherReconstruction.ContactFormal.OddLaurent

variable {k A W C : Type} [Field k] [CharZero k] [Ring A] [Algebra k A]
  [AddCommGroup W] [Module k W] [Fintype C] [DecidableEq C]

def weightedRest {n : ℕ} (v : Fin (n+1) → C)
    (l : C → (Fin n → C) → W) (c : C) : W :=
  if 0 < countColor v c then
    (divisor (k:=k) (Function.update (countColor v) c (countColor v c-1)))⁻¹ •
      restShuffle v l c
  else 0

theorem normalize_multiplicity {n : ℕ} (v : Fin (n+1) → C)
    (l : C → (Fin n → C) → W) :
    (divisor (k:=k) (countColor v))⁻¹ •
      (∑ σ : Equiv.Perm (Fin (n+1)), early v l σ) =
        ∑ c : C, weightedRest (k:=k) v l c := by
  rw [multiplicities,smul_sum]
  apply sum_congr rfl
  intro c _
  by_cases hc : 0 < countColor v c
  · rw [weightedRest,if_pos hc,← Nat.cast_smul_eq_nsmul k,smul_smul,
      mul_comm, repeated_first_factor _ _ hc]
  · have hh : countColor v c = 0 := Nat.eq_zero_of_not_pos hc
    simp [weightedRest,hh]

theorem interior_terms_zero {n : ℕ} (d : Fin (n+1) → ℤ) (v : Fin (n+1) → A)
    (pfx : ∀ i : Fin n, (Outside i.castSucc i.succ → Fin (n+1)) → ℤ)
    (slots : ∀ i : Fin n, (Outside i.castSucc i.succ → Fin (n+1)) → A →ₗ[k] W)
    (swap : ∀ a b : Fin (n+1), a ≠ b →
      v b * v a = parity k (d a*d b) • (v a * v b))
    (once : ∀ a b : Fin (n+1), a ≠ b → Odd (d a) ∨ Odd (d b)) :
    ∑ σ : Equiv.Perm (Fin (n+1)), ∑ i : Fin n,
      term i.castSucc i.succ d v (pfx i) (slots i) σ = 0 := by
  rw [sum_comm]
  apply sum_eq_zero
  intro i _
  have hi : i.castSucc ≠ i.succ := by
    intro h
    have e := congrArg Fin.val h
    change i.val = i.val+1 at e
    omega
  exact all_merges_zero d v (pfx i) (slots i) swap once hi

theorem divided_boundary {n : ℕ} (color : Fin (n+1) → C)
    (d : Fin (n+1) → ℤ) (v : Fin (n+1) → A)
    (pfx : ∀ i : Fin n, (Outside i.castSucc i.succ → Fin (n+1)) → ℤ)
    (slots : ∀ i : Fin n, (Outside i.castSucc i.succ → Fin (n+1)) → A →ₗ[k] W)
    (swap : ∀ a b : Fin (n+1), a ≠ b →
      v b * v a = parity k (d a*d b) • (v a * v b))
    (once : ∀ a b : Fin (n+1), a ≠ b → Odd (d a) ∨ Odd (d b))
    (left right : C → (Fin n → C) → W) :
    (divisor (k:=k) (countColor color))⁻¹ •
      (∑ σ : Equiv.Perm (Fin (n+1)),
        ((∑ i : Fin n, term i.castSucc i.succ d v (pfx i) (slots i) σ) +
          (early color left σ -
            parity k ((d (σ (Fin.last n))-1)*(∑ j : Fin n, (d (σ j.castSucc) - 1))) •
              late color right σ))) =
      (∑ c : C, weightedRest (k:=k) color left c) -
        (∑ c : C, weightedRest (k:=k) color right c) := by
  rw [sum_add_distrib,interior_terms_zero d v pfx slots swap once,zero_add,
    exact_outer_terms d color once,sum_sub_distrib,smul_sub,
    normalize_multiplicity,normalize_multiplicity]

#print axioms normalize_multiplicity
#print axioms interior_terms_zero
#print axioms divided_boundary
end HigherReconstruction.ContactFormal.BarAdjacent
