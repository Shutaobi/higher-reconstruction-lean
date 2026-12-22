import HigherReconstruction.D5FormalTangent

/-! Equality of the genuine ordinary maximal-ideal powers and total-degree
coefficient cutoffs, by an explicit four-variable division algorithm. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.OrdinaryFamilyJet
open V Singular
open MvPowerSeries (X C constantCoeff)
variable {K : Type*} [Field K]
local notation "m" => ordinary K
private theorem adic_coord_mem (j : V) : (X j : S K) ∈ m := Ideal.subset_span ⟨j,rfl⟩

def chosen (d : Exp) : V :=
  if d t ≠ 0 then t else if d y ≠ 0 then y else if d z ≠ 0 then z else x

theorem chosen_nonzero {d : Exp} (hd : d ≠ 0) : d (chosen d) ≠ 0 := by
  by_cases ht : d t = 0
  · by_cases hy : d y = 0
    · by_cases hz : d z = 0
      · have hx : d x ≠ 0 := by
          intro h
          apply hd
          ext j
          cases j <;> simp [ht,hy,hz,h]
        simpa [chosen,ht,hy,hz] using hx
      · simp [chosen,ht,hy,hz]
    · simp [chosen,ht,hy]
  · simp [chosen,ht]

def divideTail (j : V) (f : S K) : S K :=
  fun d => if chosen (Finsupp.single j 1 + d) = j
    then MvPowerSeries.coeff (Finsupp.single j 1 + d) f else 0

theorem divideTail_coeff (j : V) (f : S K) (d : Exp) :
    MvPowerSeries.coeff d (divideTail j f) = if chosen (Finsupp.single j 1 + d) = j
    then MvPowerSeries.coeff (Finsupp.single j 1 + d) f else 0 := rfl

theorem coeff_X_tail (j : V) (f : S K) (d : Exp) (hd : d ≠ 0) :
    MvPowerSeries.coeff d (X j * divideTail j f) = if chosen d = j then MvPowerSeries.coeff d f else 0 := by
  unfold X
  rw [MvPowerSeries.coeff_monomial_mul]
  by_cases h : Finsupp.single j 1 ≤ d
  · rw [if_pos h, one_mul, divideTail_coeff, add_tsub_cancel_of_le h]
  · rw [if_neg h]
    have hn : chosen d ≠ j := fun hJ =>
      h (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr (hJ ▸ chosen_nonzero hd)))
    rw [if_neg hn]

theorem ordinary_coordinate_division (f : S K) (hf : constantCoeff f = 0) :
    f = X t * divideTail t f + X y * divideTail y f +
        X z * divideTail z f + X x * divideTail x f := by
  ext d
  by_cases hd : d = 0
  · subst d
    simp [MvPowerSeries.coeff_zero_eq_constantCoeff, hf]
  · simp only [map_add, coeff_X_tail _ _ _ hd]
    cases chosen d <;> simp

theorem divideTail_order (j : V) {f : S K} {n : ℕ}
    (hf : ((n+1:ℕ):ℕ∞) ≤ f.order) : (n:ℕ∞) ≤ (divideTail j f).order := by
  apply MvPowerSeries.nat_le_order
  intro d hd
  rw [divideTail_coeff]
  split
  · apply MvPowerSeries.coeff_of_lt_order
    simp only [Finsupp.degree_add,Finsupp.degree_single,Nat.cast_add,Nat.cast_one]
    exact (ENat.coe_lt_coe.mpr (show 1+d.degree < n+1 by omega)).trans_le hf
  · rfl

theorem ordinary_order {n : ℕ} {f : S K} (hf : (n:ℕ∞) ≤ f.order) : f ∈ m^n := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    have h0 : constantCoeff f = 0 := by
      rw [← MvPowerSeries.coeff_zero_eq_constantCoeff]
      apply MvPowerSeries.coeff_of_lt_order
      simpa only [Finsupp.degree_zero,Nat.cast_zero] using
        (lt_of_lt_of_le (show (0:ℕ∞) < ((n+1:ℕ):ℕ∞) from by exact_mod_cast Nat.succ_pos n) hf)
    have hs (j : V) : X j * divideTail j f ∈ m^(n+1) := by
      rw [pow_succ']
      exact Ideal.mul_mem_mul (adic_coord_mem j) (ih (divideTail_order j hf))
    rw [ordinary_coordinate_division f h0]
    exact Ideal.add_mem _ (Ideal.add_mem _ (Ideal.add_mem _ (hs t) (hs y)) (hs z)) (hs x)

theorem const_zero_in_ordinary {f : S K} (hf : f ∈ m) : constantCoeff f = 0 := by
  have h : m ≤ RingHom.ker constantCoeff := by
    rw [ordinary,Ideal.span_le]
    rintro a ⟨j,rfl⟩
    simp
  exact h hf

theorem order_ordinary {n : ℕ} {f : S K} (hf : f ∈ m^n) : (n:ℕ∞) ≤ f.order := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    rw [pow_succ] at hf
    refine Submodule.mul_induction_on (C := fun a : S K => (↑(n+1):ℕ∞) ≤ a.order) hf ?_ ?_
    · intro a ha b hb
      rw [Nat.cast_add,Nat.cast_one]
      apply le_trans (add_le_add (ih ha) (order_one_le_of_const_zero _ (const_zero_in_ordinary hb)))
      exact MvPowerSeries.le_order_mul
    · intro a b ha hb
      exact (le_min ha hb).trans MvPowerSeries.min_order_le_add

theorem mem_pow_iff_order {n : ℕ} {f : S K} :
    f ∈ m^n ↔ (n:ℕ∞) ≤ f.order := ⟨order_ordinary,ordinary_order⟩

end HigherReconstruction.D5Contact.Formal.OrdinaryFamilyJet
#print axioms HigherReconstruction.D5Contact.Formal.OrdinaryFamilyJet.ordinary_coordinate_division
#print axioms HigherReconstruction.D5Contact.Formal.OrdinaryFamilyJet.mem_pow_iff_order
