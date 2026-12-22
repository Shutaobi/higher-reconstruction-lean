import HigherReconstruction.FormalSeriesPartial
import Mathlib.RingTheory.MvPowerSeries.Substitution
import Mathlib.RingTheory.Ideal.Maps

/-!
# Explicit division by selected formal coordinates

Erasing a coordinate has an explicit coefficient-shift primitive.
Iterating this equality applies to an arbitrary finite selection
of coordinates; no regular-sequence or ring-domain assumption is used.
-/

namespace HigherReconstruction.FormalCoordinateErasure

open MvPowerSeries FormalSeriesPartial

noncomputable section

variable {R σ : Type*} [CommRing R] [DecidableEq σ]

def mask (T : Finset σ) (i : σ) : R := if i ∈ T then 0 else 1

def erase (T : Finset σ) : MvPowerSeries σ R →+* MvPowerSeries σ R :=
  MvPowerSeries.rescale (mask T)

def coordinateIdeal (T : Finset σ) : Ideal (MvPowerSeries σ R) :=
  Ideal.span ((X : σ → MvPowerSeries σ R) '' (↑T : Set σ))

omit [DecidableEq σ] in
theorem X_mem (T : Finset σ) (i : σ) (hi : i ∈ T) :
    X i ∈ coordinateIdeal (R := R) T :=
  Ideal.subset_span ⟨i, hi, rfl⟩

@[simp] theorem erase_X (T : Finset σ) (i : σ) :
    erase T (X (R := R) i) = if i ∈ T then 0 else X i := by
  rw [erase, rescale_eq_subst, subst_X (HasSubst.smul_X _)]
  by_cases h : i ∈ T <;> simp [mask, h]

@[simp] theorem erase_C (T : Finset σ) (r : R) :
    erase T (MvPowerSeries.C r) = MvPowerSeries.C r := by
  rw [erase, ← rescaleAlgHom_apply]
  exact (MvPowerSeries.rescaleAlgHom (mask T)).commutes r

theorem erase_insert (T : Finset σ) (i : σ) (F : MvPowerSeries σ R) :
    erase (insert i T) F = erase T (erase {i} F) := by
  have h : mask (R := R) (insert i T) = mask {i} * mask T := by
    funext j
    by_cases h : j = i
    · subst j
      simp [mask]
    · by_cases hj : j ∈ T <;> simp [mask, h, hj]
  rw [erase, erase, erase, rescale_rescale, h]

theorem coeff_erase_single (i : σ) (F : MvPowerSeries σ R) (n : Index σ) :
    coeff n (erase {i} F) = if n i = 0 then coeff n F else 0 := by
  rw [erase, coeff_rescale]
  have h : n.prod (fun j m ↦ mask (R := R) {i} j ^ m) =
      if n i = 0 then 1 else 0 := by
    split_ifs with hn
    · rw [Finsupp.prod]
      apply Finset.prod_eq_one
      intro j _
      by_cases hji : j = i
      · subst j
        simp [mask, hn]
      · simp [mask, hji]
    · rw [Finsupp.prod]
      exact Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hn) (by simp [mask, zero_pow hn])
  rw [h]
  split_ifs <;> simp

/-- Coefficient shift inverse to multiplication by X on the positive
X-degree part. -/
def divideX (i : σ) (F : MvPowerSeries σ R) : MvPowerSeries σ R :=
  fun n ↦ coeff (n + bump i) F

theorem erase_single_difference (i : σ) (F : MvPowerSeries σ R) :
    F - erase {i} F = X i * divideX i F := by
  apply MvPowerSeries.ext
  intro n
  rw [map_sub, coeff_erase_single, MvPowerSeries.X, coeff_monomial_mul, one_mul]
  change _ = if bump i ≤ n then coeff ((n - bump i) + bump i) F else 0
  by_cases h : bump i ≤ n
  · have hi : n i ≠ 0 := by
      have he := h i
      rw [bump_here] at he
      omega
    rw [if_neg hi, if_pos h, tsub_add_cancel_of_le h, sub_zero]
  · have hi : n i = 0 := Nat.eq_zero_of_not_pos (fun hp ↦ h (can_drop hp))
    rw [if_pos hi, if_neg h, sub_self]

theorem erase_difference_mem (T : Finset σ) (F : MvPowerSeries σ R) :
    F - erase T F ∈ coordinateIdeal T := by
  induction T using Finset.induction_on generalizing F with
  | empty =>
    have hz : erase (∅ : Finset σ) F = F := by
      simp [erase, show mask (R := R) (∅ : Finset σ) = 1 from funext (fun _ ↦ by simp [mask]),
        rescale_one]
    rw [hz, sub_self]
    exact Ideal.zero_mem _
  | insert i T _ ih =>
    rw [erase_insert]
    have h1 : F - erase {i} F ∈ coordinateIdeal (insert i T) := by
      rw [erase_single_difference]
      exact Ideal.mul_mem_right _ _ (X_mem _ _ (Finset.mem_insert_self _ _))
    have hle : coordinateIdeal (R := R) T ≤ coordinateIdeal (insert i T) := by
      apply Ideal.span_le.mpr
      rintro _ ⟨j, hj, rfl⟩
      exact X_mem _ _ (Finset.mem_insert_of_mem hj)
    have eq : F - erase T (erase {i} F) = (F - erase {i} F) +
        (erase {i} F - erase T (erase {i} F)) := by abel
    rw [eq]
    exact Ideal.add_mem _ h1 (hle (ih (erase {i} F)))

theorem coordinate_erase_kernel (T : Finset σ) :
    RingHom.ker (erase (R := R) T) = coordinateIdeal T := by
  apply le_antisymm
  · intro F hF
    have hh : erase (R := R) T F = 0 := hF
    simpa only [hh, sub_zero] using erase_difference_mem T F
  · apply Ideal.span_le.mpr
    rintro _ ⟨i, hi, rfl⟩
    change erase T (X (R := R) i) = 0
    rw [erase_X, if_pos (show i ∈ T from hi)]

omit [DecidableEq σ] in
/-- Exact injectivity of a coordinate even over a ring with zero divisors. -/
theorem coordinate_regular (i : σ) (F : MvPowerSeries σ R)
    (h : X i * F = 0) : F = 0 := by
  apply MvPowerSeries.ext
  intro n
  have e := congrArg (coeff (bump i + n)) h
  change coeff (bump i + n) (monomial (bump i) 1 * F) = coeff (bump i + n) 0 at e
  simpa only [coeff_add_monomial_mul, one_mul, map_zero] using e

#print axioms erase_single_difference
#print axioms coordinate_erase_kernel
#print axioms coordinate_regular

end

end HigherReconstruction.FormalCoordinateErasure

