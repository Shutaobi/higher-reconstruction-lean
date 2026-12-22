import Mathlib.RingTheory.MvPowerSeries.Basic
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Tactic.Ring

/-!
# Coordinate derivations on algebraic multivariate formal series

The coefficient of x^m in ∂ᵢF is (mᵢ+1) [x^(m+eᵢ)]F.
Leibniz comes from the exact antidiagonal reindexing; no analytic
convergence, polynomial-density argument, or external soft input.
Used in the diagonal Hessian calculation of Lemma 2.2.
-/

namespace HigherReconstruction.FormalSeriesPartial

open Finset Finsupp MvPowerSeries

noncomputable section

variable {I R : Type*} [CommRing R]

abbrev Index (I : Type*) := I →₀ ℕ
def bump (i : I) : Index I := single i 1

@[simp] theorem bump_here (i : I) : bump i i = 1 := by simp [bump]
theorem bump_other {i j : I} (h : j ≠ i) : bump i j = 0 := by simp [bump, h]

theorem can_drop {p : Index I} {i : I} (pos : 0 < p i) : bump i ≤ p :=
  single_le_iff.mpr pos

variable [DecidableEq I] in
theorem shift_weight (i : I) (m : Index I) (f : Index I → Index I → R) :
    (∑ p ∈ antidiagonal (m + bump i), (p.1 i : R) * f p.1 p.2) =
      ∑ p ∈ antidiagonal m, ((p.1 i + 1 : ℕ) : R) * f (p.1 + bump i) p.2 := by
  classical
  rw [← Finset.sum_filter_of_ne (p := fun p : Index I × Index I ↦ 0 < p.1 i)
    (fun p _ hp ↦ by
      by_contra! h
      have hz : p.1 i = 0 := Nat.eq_zero_of_le_zero h
      exact hp (by rw [hz, Nat.cast_zero, zero_mul]))]
  refine Finset.sum_bij'
    (fun p _ ↦ (p.1 - bump i, p.2))
    (fun p _ ↦ (p.1 + bump i, p.2)) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    obtain ⟨hs, hn⟩ := mem_filter.mp hp
    rw [mem_antidiagonal] at hs ⊢
    apply add_right_cancel (b := bump i)
    calc
      (p.1 - bump i + p.2) + bump i =
          (p.1 - bump i + bump i) + p.2 := by ac_rfl
      _ = _ := by rw [tsub_add_cancel_of_le (can_drop hn), hs]
  · intro p hp
    rw [mem_filter, mem_antidiagonal]
    constructor
    · have hp' := mem_antidiagonal.mp hp
      change p.1 + bump i + p.2 = m + bump i
      rw [add_right_comm, hp']
    · simp [Finsupp.add_apply]
  · intro p hp
    exact Prod.ext (tsub_add_cancel_of_le (can_drop (mem_filter.mp hp).2)) rfl
  · intro p _
    exact Prod.ext (add_tsub_cancel_right _ _) rfl
  · intro p hp
    have hh := tsub_add_cancel_of_le (can_drop (mem_filter.mp hp).2)
    have hi := DFunLike.congr_fun hh i
    rw [Finsupp.add_apply, bump_here] at hi
    simp only [hh, hi]

def onSeries (i : I) (φ : MvPowerSeries I R) : MvPowerSeries I R :=
  fun m ↦ ((m i + 1 : ℕ) : R) * MvPowerSeries.coeff (m + bump i) φ

@[simp] theorem coeff_onSeries (i : I) (φ : MvPowerSeries I R) (m : Index I) :
    MvPowerSeries.coeff m (onSeries i φ) =
      ((m i + 1 : ℕ) : R) * MvPowerSeries.coeff (m + bump i) φ := rfl

theorem add_onSeries (i : I) (φ ψ : MvPowerSeries I R) :
    onSeries i (φ + ψ) = onSeries i φ + onSeries i ψ := by
  apply MvPowerSeries.ext
  intro m
  simp only [coeff_onSeries, map_add, mul_add]

theorem smul_onSeries (i : I) (r : R) (φ : MvPowerSeries I R) :
    onSeries i (r • φ) = r • onSeries i φ := by
  apply MvPowerSeries.ext
  intro m
  simp only [coeff_onSeries, MvPowerSeries.coeff_smul]
  ring

variable [DecidableEq I]

theorem mul_onSeries (i : I) (φ ψ : MvPowerSeries I R) :
    onSeries i (φ * ψ) = onSeries i φ * ψ + φ * onSeries i ψ := by
  apply MvPowerSeries.ext
  intro m
  rw [coeff_onSeries, MvPowerSeries.coeff_mul, Finset.mul_sum, map_add,
    MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul]
  calc
    _ = ∑ p ∈ antidiagonal (m + bump i),
      ((p.1 i : R) + (p.2 i : R)) * (MvPowerSeries.coeff p.1 φ * MvPowerSeries.coeff p.2 ψ) := by
      apply Finset.sum_congr rfl
      intro p hp
      have eq := DFunLike.congr_fun (mem_antidiagonal.mp hp) i
      rw [Finsupp.add_apply, Finsupp.add_apply, bump_here] at eq
      rw [← Nat.cast_add, eq]
    _ = (∑ p ∈ antidiagonal (m + bump i),
          (p.1 i : R) * (MvPowerSeries.coeff p.1 φ * MvPowerSeries.coeff p.2 ψ)) +
        (∑ p ∈ antidiagonal (m + bump i),
          (p.2 i : R) * (MvPowerSeries.coeff p.1 φ * MvPowerSeries.coeff p.2 ψ)) := by
      simp only [add_mul, Finset.sum_add_distrib]
    _ = _ := by
      congr 1
      · rw [shift_weight i m (fun p q ↦ MvPowerSeries.coeff p φ * MvPowerSeries.coeff q ψ)]
        apply Finset.sum_congr rfl
        intro p _
        rw [coeff_onSeries, mul_assoc]
      · rw [Finsupp.sum_antidiagonal_swap (m + bump i)
          (fun p q ↦ (q i : R) * (MvPowerSeries.coeff p φ * MvPowerSeries.coeff q ψ)),
          shift_weight i m (fun p q ↦ MvPowerSeries.coeff q φ * MvPowerSeries.coeff p ψ),
          Finsupp.sum_antidiagonal_swap m (fun p q ↦
            ((p i + 1 : ℕ) : R) * (MvPowerSeries.coeff q φ * MvPowerSeries.coeff (p + bump i) ψ))]
        apply Finset.sum_congr rfl
        intro p _
        rw [coeff_onSeries]
        ring

/-- The actual k-linear derivation on k[[xᵢ]]. -/
def coordDeriv (i : I) : Derivation R (MvPowerSeries I R) (MvPowerSeries I R) :=
  Derivation.mk'
    { toFun := onSeries i, map_add' := add_onSeries i, map_smul' := smul_onSeries i }
    (fun φ ψ => by
      change onSeries i (φ * ψ) = φ * onSeries i ψ + ψ * onSeries i φ
      rw [mul_onSeries, mul_comm (onSeries i φ) ψ, add_comm])

@[simp] theorem coeff_partial (i : I) (φ : MvPowerSeries I R) (m : Index I) :
    MvPowerSeries.coeff m (coordDeriv (R := R) i φ) =
      ((m i + 1 : ℕ) : R) * MvPowerSeries.coeff (m + bump i) φ := rfl

theorem mixed_partials (i j : I) (φ : MvPowerSeries I R) :
    coordDeriv (R := R) i (coordDeriv (R := R) j φ) = coordDeriv (R := R) j (coordDeriv (R := R) i φ) := by
  by_cases h : i = j
  · subst j
    rfl
  · apply MvPowerSeries.ext
    intro m
    simp only [coeff_partial, Finsupp.add_apply, bump_other h, bump_other (Ne.symm h),
      add_zero, add_right_comm m (bump i) (bump j)]
    ring

#print axioms shift_weight
#print axioms mul_onSeries
#print axioms coordDeriv
#print axioms mixed_partials

end

end HigherReconstruction.FormalSeriesPartial
