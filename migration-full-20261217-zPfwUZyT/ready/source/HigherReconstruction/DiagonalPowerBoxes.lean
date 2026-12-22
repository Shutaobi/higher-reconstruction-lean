import HigherReconstruction.CompletedDiagonalFormal

/-!
# Separate powers in the closed-point Koszul tower (§2)

Stage r kills each Xᵢ^(r+1), not the (r+1)-st power of the maximal ideal.
The coefficient-box description gives both regularity of each new coordinate
and actual gluing, without any adic-completeness hypothesis.
-/

namespace HigherReconstruction.DiagonalPowerBoxes

noncomputable section
open MvPowerSeries
variable {A J : Type*} [CommRing A]

abbrev R (A J : Type*) := MvPowerSeries J A

def powers (A : Type*) [CommRing A] (s : Finset J) (r : ℕ) : Ideal (R A J) :=
  Ideal.span ((fun i => (X i : R A J) ^ (r+1)) '' (s : Set J))

def inside (s : Finset J) (r : ℕ) (n : J →₀ ℕ) : Prop := ∀ i ∈ s, n i ≤ r

@[simp] theorem powers_empty (r : ℕ) : powers A (∅ : Finset J) r = ⊥ := by
  simp [powers]

theorem powers_insert [DecidableEq J] (s : Finset J) (r : ℕ) (i : J) :
    powers A (insert i s) r = Ideal.span {(X i : R A J) ^ (r+1)} ⊔ powers A s r := by
  simp only [powers, Finset.coe_insert, Set.image_insert_eq, Ideal.span_insert]

theorem shift (i : J) (r : ℕ) (x : R A J) (n : J →₀ ℕ) :
    coeff (Finsupp.single i (r+1) + n) (((X i)^ (r+1)) * x) = coeff n x := by
  rw [X_pow_eq, coeff_add_monomial_mul, one_mul]

theorem low (i : J) (r : ℕ) (x : R A J) (n : J →₀ ℕ) (h : n i ≤ r) :
    coeff n (((X i)^ (r+1)) * x) = 0 := by
  rw [X_pow_eq, coeff_monomial_mul, if_neg]
  exact fun he => Nat.not_succ_le_self r ((Finsupp.single_le_iff.mp he).trans h)

theorem mem_powers (s : Finset J) (r : ℕ) (x : R A J) :
    x ∈ powers A s r ↔ ∀ n, inside s r n → coeff n x = 0 := by
  classical
  induction s using Finset.induction_on generalizing x with
  | empty =>
    simp [inside, eq_zero_iff_forall_coeff_zero]
  | @insert i s hi ih =>
    rw [powers_insert, Submodule.mem_sup]
    constructor
    · rintro ⟨y, hy, z, hz, rfl⟩ n hn
      obtain ⟨p, rfl⟩ := Ideal.mem_span_singleton.mp hy
      rw [map_add, low i r p n (hn i (Finset.mem_insert_self i s)), zero_add]
      exact (ih z).mp hz n fun j hj => hn j (Finset.mem_insert_of_mem hj)
    · intro hx
      let q : R A J := fun n => coeff (Finsupp.single i (r+1) + n) x
      refine ⟨(X i)^(r+1) * q, Ideal.mem_span_singleton.mpr (dvd_mul_right _ _),
        x - (X i)^(r+1) * q, (ih _).mpr ?_, add_sub_cancel _ _⟩
      intro n hn
      rw [map_sub, sub_eq_zero]
      by_cases h : n i ≤ r
      · rw [low i r q n h]
        exact hx n fun j hj => by
          rcases Finset.mem_insert.mp hj with rfl | hj'
          · exact h
          · exact hn j hj'
      · have hle : Finsupp.single i (r+1) ≤ n := Finsupp.single_le_iff.mpr (Nat.lt_of_not_ge h)
        rw [X_pow_eq, coeff_monomial_mul, if_pos hle, one_mul, coeff_apply q]
        change _ = coeff (Finsupp.single i (r+1) + (n - Finsupp.single i (r+1))) x
        rw [add_tsub_cancel_of_le hle]

theorem regular (s : Finset J) (r : ℕ) {i : J} (hi : i ∉ s) (x : R A J)
    (hx : (X i)^(r+1) * x ∈ powers A s r) : x ∈ powers A s r := by
  rw [mem_powers] at hx ⊢
  intro n hn
  rw [← shift i r x n]
  apply hx
  intro j hj
  have hji : j ≠ i := fun h => hi (h ▸ hj)
  rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hji, zero_add]
  exact hn j hj

theorem descending (s : Finset J) {r t : ℕ} (hrt : r ≤ t) :
    powers A s t ≤ powers A s r := by
  intro x hx
  rw [mem_powers] at hx ⊢
  exact fun n hn => hx n fun i hi => (hn i hi).trans hrt

theorem inside_bound [Fintype J] (n : J →₀ ℕ) :
    inside Finset.univ (Finset.univ.sup n) n :=
  fun _ hi => Finset.le_sup hi

theorem separated [Fintype J] (x : R A J)
    (hx : ∀ r, x ∈ powers A Finset.univ r) : x = 0 := by
  exact eq_zero_iff_forall_coeff_zero.mpr fun n =>
    (mem_powers _ _ _).mp (hx _) n (inside_bound n)

theorem glue [Fintype J] (x : ℕ → R A J)
    (hx : ∀ r, x (r+1) - x r ∈ powers A Finset.univ r) :
    ∃ y : R A J, ∀ r, y - x r ∈ powers A Finset.univ r := by
  have stable (n : J →₀ ℕ) (r : ℕ) (hn : inside Finset.univ r n) :
      ∀ t, r ≤ t → coeff n (x t) = coeff n (x r) := by
    intro t hrt
    induction t, hrt using Nat.le_induction with
    | base => rfl
    | succ t hrt ih =>
      have h := (mem_powers _ _ _).mp (hx t) n fun i hi => (hn i hi).trans hrt
      rw [map_sub, sub_eq_zero] at h
      exact h.trans ih
  refine ⟨(fun n => coeff n (x (Finset.univ.sup n))), fun r => (mem_powers _ _ _).mpr ?_⟩
  intro n hn
  rw [map_sub, sub_eq_zero]
  exact (stable n _ (inside_bound n) r (Finset.sup_le hn)).symm

#print axioms mem_powers
#print axioms regular
#print axioms glue

end
end HigherReconstruction.DiagonalPowerBoxes

