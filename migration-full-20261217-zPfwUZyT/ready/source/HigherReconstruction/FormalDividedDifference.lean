import HigherReconstruction.FormalSeriesPartial
import Mathlib.Tactic.FieldSimp

/-!
# Averaging formal divided differences in the coordinate differences

Use I for a-coordinates and J for the untouched coordinates y.
For a formal series G(a,y), its averaged derivative Bᵢ is defined
coefficientwise by the formal integral ∫₀¹ (∂ᵢG)(v a,y) dv.
The total a-degree fixes the denominator, so no convergence is used.
-/

namespace HigherReconstruction.FormalDividedDifference

open MvPowerSeries FormalSeriesPartial Finset

noncomputable section

variable {k R I J : Type*} [Field k] [CharZero k] [CommRing R] [Algebra k R]
  [Fintype I] [DecidableEq I] [DecidableEq J]

abbrev Series (R I J : Type*) := MvPowerSeries (I ⊕ J) R

def mass (n : Index (I ⊕ J)) : ℕ :=
  ∑ i, n (Sum.inl i)

omit [DecidableEq I] [DecidableEq J] in
theorem mass_add (m n : Index (I ⊕ J)) :
    mass (m + n) = mass m + mass n := by
  simp only [mass, Finsupp.add_apply, Finset.sum_add_distrib]

omit [DecidableEq I] [DecidableEq J] in
@[simp] theorem mass_bump (i : I) : mass (bump (Sum.inl i : I ⊕ J)) = 1 := by
  rw [mass, Finset.sum_eq_single i]
  · exact bump_here _
  · intro j _ hj
    exact bump_other (fun h ↦ hj (Sum.inl.inj h))
  · simp

/-- Forget the monomials of positive a-degree. -/
def cut (G : Series R I J) : Series R I J :=
  fun n ↦ if mass n = 0 then coeff n G else 0

omit [DecidableEq I] [DecidableEq J] in
@[simp] theorem coeff_cut (G : Series R I J) (m : Index (I ⊕ J)) :
    coeff m (cut G) = if mass m = 0 then coeff m G else 0 := rfl

def average (i : I) (G : Series R I J) : Series R I J :=
  fun m =>
    ((((m (Sum.inl i) + 1 : ℕ) : k) / ((mass m + 1 : ℕ) : k)) •
      coeff (m + bump (Sum.inl i)) G)

omit [CharZero k] [DecidableEq I] [DecidableEq J] in
@[simp] theorem coeff_average (i : I) (G : Series R I J) (m : Index (I ⊕ J)) :
    coeff m (average (k := k) i G) =
      (((m (Sum.inl i) + 1 : ℕ) : k) / ((mass m + 1 : ℕ) : k)) •
        coeff (m + bump (Sum.inl i)) G := rfl

omit [DecidableEq I] [DecidableEq J] in
/-- Multiplication by aᵢ restores the removed index and yields the
coefficient ratio nᵢ / |n_a|. -/
theorem weighted_axis (i : I) (G : Series R I J) (m : Index (I ⊕ J)) :
    coeff m (X (Sum.inl i) * average (k := k) i G) =
      ((m (Sum.inl i) : k) / (mass m : k)) • coeff m G := by
  rw [MvPowerSeries.X, coeff_monomial_mul, one_mul]
  change (if bump (Sum.inl i) ≤ m then coeff (m - bump (Sum.inl i)) (average (k := k) i G) else 0) = _
  split_ifs with h
  · have eq := tsub_add_cancel_of_le h
    have hei := DFunLike.congr_fun eq (Sum.inl i)
    rw [Finsupp.add_apply, bump_here] at hei
    have hm := congrArg mass eq
    rw [mass_add, mass_bump] at hm
    rw [coeff_average, eq, hei, hm]
  · have hz : m (Sum.inl i) = 0 := Nat.eq_zero_of_not_pos (fun hh ↦ h (can_drop hh))
    simp [hz]

omit [DecidableEq I] [DecidableEq J] in
/-- The exact coefficientwise relative Euler/divided-difference
identity, valid for arbitrary multivariate formal power series G. -/
theorem factor (G : Series R I J) :
    G - cut G = ∑ i : I, X (Sum.inl i) * average (k := k) i G := by
  apply MvPowerSeries.ext
  intro m
  rw [map_sub, coeff_cut, map_sum,
    Finset.sum_congr rfl (fun i _ ↦ weighted_axis (k := k) i G m),
    ← Finset.sum_smul]
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul, ← Nat.cast_sum, ← div_eq_mul_inv]
  change coeff m G - (if mass m = 0 then coeff m G else 0) =
    ((mass m : k) / (mass m : k)) • coeff m G
  by_cases hm : mass m = 0
  · simp [hm]
  · rw [if_neg hm, sub_zero, div_self (Nat.cast_ne_zero.mpr hm), one_smul]

omit [DecidableEq I] [DecidableEq J] in
/-- Add the distinguished independent period-ratio direction,
a₀=1−s, b₀=cut G. -/
theorem factor_with_period (G : Series R I J) (s : R) :
    G - MvPowerSeries.C s * cut G =
      MvPowerSeries.C (1 - s) * cut G +
        ∑ i : I, X (Sum.inl i) * average (k := k) i G := by
  rw [← factor (k := k), map_sub, map_one]
  ring

omit [CharZero k] in
/-- The averaged difference agrees with ∂ᵢG on the diagonal. -/
theorem average_diagonal (i : I) (G : Series R I J) :
    cut (average (k := k) i G) = cut (coordDeriv (R := R) (Sum.inl i) G) := by
  apply MvPowerSeries.ext
  intro m
  rw [coeff_cut, coeff_cut]
  split_ifs with h
  · rw [coeff_average, coeff_partial, h, zero_add, Nat.cast_one, div_one,
      Algebra.smul_def, map_natCast]
  · rfl

/-- For hᵢⱼ chosen by averaging Bᵢ again in the aⱼ direction, its
restriction to the diagonal gives exactly half the second derivative.
This holds also for i=j, with the coefficient multiplicity retained. -/
theorem average_twice_diagonal (i j : I) (G : Series R I J) :
    cut (average (k := k) j (average (k := k) i G)) =
      ((2 : k)⁻¹) • cut (coordDeriv (R := R) (Sum.inl j) (coordDeriv (R := R) (Sum.inl i) G)) := by
  apply MvPowerSeries.ext
  intro m
  rw [coeff_cut, LinearMap.map_smul_of_tower, coeff_cut]
  split_ifs with h
  · simp only [coeff_average, coeff_partial, mass_add, mass_bump, h, zero_add,
      Nat.cast_one, Nat.cast_add, div_eq_mul_inv, inv_one,
      Algebra.smul_def, map_mul, map_natCast, map_add, map_one]
    ring_nf
  · rw [smul_zero]

#print axioms weighted_axis
#print axioms factor_with_period
#print axioms average_diagonal
#print axioms average_twice_diagonal

end

end HigherReconstruction.FormalDividedDifference
