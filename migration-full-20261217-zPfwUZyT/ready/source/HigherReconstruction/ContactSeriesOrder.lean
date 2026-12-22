import HigherReconstruction.ContactSeriesVector
import Mathlib.RingTheory.MvPowerSeries.Order

/-! Actual power-ideal filtration of k[[X]] for any finite coordinate set.
The reverse direction uses explicit coordinate division, not the finite
four-coordinate theorem for the D5 example. -/

noncomputable section
namespace HigherReconstruction.ContactFormal.Series
open Finset Finsupp MvPowerSeries

variable {k J : Type*} [Field k] [Fintype J] [DecidableEq J]

def coordIdeal (k J : Type*) [Field k] : Ideal (S (k:=k) (J:=J)) :=
  Ideal.span (Set.range (MvPowerSeries.X : J → S (k:=k) (J:=J)))

def chooseCoord {d : J →₀ ℕ} (hd : d ≠ 0) : J :=
  Classical.choose (show ∃ j, d j ≠ 0 from by
    by_contra! h
    exact hd (Finsupp.ext h))

omit [DecidableEq J] in
theorem chooseCoord_pos {d : J →₀ ℕ} (hd : d ≠ 0) :
    d (chooseCoord hd) ≠ 0 := Classical.choose_spec
      (show ∃ j, d j ≠ 0 from by
        by_contra! h
        exact hd (Finsupp.ext h))

def coordTail (j : J) (f : S (k:=k) (J:=J)) : S (k:=k) (J:=J) :=
  fun d => if h : Finsupp.single j 1 + d ≠ 0 then
    if chooseCoord h = j then MvPowerSeries.coeff (Finsupp.single j 1 + d) f else 0
    else 0

theorem coeff_coord_tail (j : J) (f : S (k:=k) (J:=J)) {d : J →₀ ℕ} (hd : d ≠ 0) :
    MvPowerSeries.coeff d (MvPowerSeries.X j * coordTail j f) =
      if chooseCoord hd = j then MvPowerSeries.coeff d f else 0 := by
  unfold MvPowerSeries.X
  rw [MvPowerSeries.coeff_monomial_mul]
  by_cases h : Finsupp.single j 1 ≤ d
  · rw [if_pos h, one_mul]
    change (if h' : Finsupp.single j 1 + (d-Finsupp.single j 1) ≠ 0 then
      if chooseCoord h' = j then MvPowerSeries.coeff (Finsupp.single j 1 + (d-Finsupp.single j 1)) f
      else 0 else 0) = _
    rw [add_tsub_cancel_of_le h, dif_pos hd]
  · rw [if_neg h]
    have hn : chooseCoord hd ≠ j := fun hh =>
      h (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr (hh ▸ chooseCoord_pos hd)))
    rw [if_neg hn]

theorem coord_division (f : S (k:=k) (J:=J)) (h0 : constantCoeff f = 0) :
    f = ∑ j, MvPowerSeries.X j * coordTail j f := by
  ext d
  by_cases hd : d = 0
  · subst d
    rw [coeff_zero_eq_constantCoeff,h0,map_sum]
    simp
  · simp only [map_sum, coeff_coord_tail _ _ hd]
    simp

theorem coord_tail_order (j : J) {f : S (k:=k) (J:=J)} {n : ℕ}
    (hf : ((n+1:ℕ):ℕ∞) ≤ f.order) : (n:ℕ∞) ≤ (coordTail j f).order := by
  apply MvPowerSeries.nat_le_order
  intro d hd
  change (if h : Finsupp.single j 1 + d ≠ 0 then
    if chooseCoord h = j then MvPowerSeries.coeff (Finsupp.single j 1 + d) f else 0
    else 0) = 0
  split
  · split
    · apply MvPowerSeries.coeff_of_lt_order
      simp only [Finsupp.degree_add,Finsupp.degree_single,Nat.cast_add,Nat.cast_one]
      exact (ENat.coe_lt_coe.mpr (show 1+d.degree < n+1 by omega)).trans_le hf
    · rfl
  · rfl

theorem order_coordIdeal {n : ℕ} {f : S (k:=k) (J:=J)} (hf : (n:ℕ∞) ≤ f.order) :
    f ∈ coordIdeal k J ^ n := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    have h0 : constantCoeff f = 0 := by
      rw [← coeff_zero_eq_constantCoeff]
      apply MvPowerSeries.coeff_of_lt_order
      simpa only [Finsupp.degree_zero,Nat.cast_zero] using
        (lt_of_lt_of_le (show (0:ℕ∞) < ((n+1:ℕ):ℕ∞) from by exact_mod_cast Nat.succ_pos n) hf)
    rw [coord_division f h0]
    apply (coordIdeal k J ^ (n+1)).sum_mem
    intro j _
    rw [pow_succ']
    exact Ideal.mul_mem_mul (Ideal.subset_span ⟨j,rfl⟩) (ih (coord_tail_order j hf))

omit [Fintype J] [DecidableEq J] in
theorem coordIdeal_const_zero {f : S (k:=k) (J:=J)} (hf : f ∈ coordIdeal k J) :
    constantCoeff f = 0 := by
  have h : coordIdeal k J ≤ RingHom.ker constantCoeff := by
    rw [coordIdeal,Ideal.span_le]
    rintro a ⟨j,rfl⟩
    simp
  exact h hf

omit [Fintype J] [DecidableEq J] in
theorem order_one_le_of_const_zero (f : S (k:=k) (J:=J)) (hf : constantCoeff f = 0) :
    (1:ℕ∞) ≤ f.order := by
  apply MvPowerSeries.nat_le_order (n:=1)
  intro d hd
  have h : d=0 := (Finsupp.degree_eq_zero_iff d).mp (by omega)
  rw [h,MvPowerSeries.coeff_zero_eq_constantCoeff,hf]

omit [Fintype J] [DecidableEq J] in
theorem coordIdeal_order {n : ℕ} {f : S (k:=k) (J:=J)} (hf : f ∈ coordIdeal k J ^ n) :
    (n:ℕ∞) ≤ f.order := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    rw [pow_succ] at hf
    refine Submodule.mul_induction_on (C := fun a : S (k:=k) (J:=J) => (↑(n+1):ℕ∞) ≤ a.order) hf ?_ ?_
    · intro a ha b hb
      rw [Nat.cast_add,Nat.cast_one]
      apply le_trans (add_le_add (ih ha) (order_one_le_of_const_zero _ (coordIdeal_const_zero hb)))
      exact MvPowerSeries.le_order_mul
    · intro a b ha hb
      exact (le_min ha hb).trans MvPowerSeries.min_order_le_add

theorem coord_mem_pow_iff {n : ℕ} {f : S (k:=k) (J:=J)} :
    f ∈ coordIdeal k J ^ n ↔ (n:ℕ∞) ≤ f.order :=
  ⟨coordIdeal_order,order_coordIdeal⟩

#print axioms coord_mem_pow_iff
end HigherReconstruction.ContactFormal.Series
