import HigherReconstruction.D5GeoCoordinates
import Mathlib.RingTheory.MvPowerSeries.Order

/-!
# Exact jets for the three transverse variables over an arbitrary coefficient ring

This is the coefficient-ring variant of the four-variable division in D5OrdinaryAdic.
No field hypothesis and in particular no claim that the transverse ideal is maximal.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.GenericChart
open Chart
open MvPowerSeries (X C constantCoeff)
variable {K : Type*} [CommRing K]
abbrev Multi := Axis →₀ ℕ
def vars (K : Type*) [CommRing K] : Ideal (Ring3 K) := Ideal.span (Set.range X)
local notation "m" => vars K
open Chart.Axis
theorem coord (j : Axis) : (X j : Ring3 K) ∈ m := Ideal.subset_span ⟨j,rfl⟩

def chosen (d : Multi) : Axis :=
  if d u ≠ 0 then u else if d z ≠ 0 then z else x

theorem chosen_nonzero {d : Multi} (hd : d ≠ 0) : d (chosen d) ≠ 0 := by
  by_cases hu : d u = 0
  · by_cases hz : d z = 0
    · have hx : d x ≠ 0 := by
        intro h
        apply hd
        ext j
        cases j <;> simp [hu,hz,h]
      simpa [chosen,hu,hz] using hx
    · simp [chosen,hu,hz]
  · simp [chosen,hu]

def divideTail (j : Axis) (f : Ring3 K) : Ring3 K :=
  fun d => if chosen (Finsupp.single j 1 + d) = j
    then MvPowerSeries.coeff (Finsupp.single j 1 + d) f else 0

theorem divideTail_coeff (j : Axis) (f : Ring3 K) (d : Multi) :
    MvPowerSeries.coeff d (divideTail j f) = if chosen (Finsupp.single j 1 + d) = j
    then MvPowerSeries.coeff (Finsupp.single j 1 + d) f else 0 := rfl

theorem coeff_X_tail (j : Axis) (f : Ring3 K) (d : Multi) (hd : d ≠ 0) :
    MvPowerSeries.coeff d (X j * divideTail j f) = if chosen d = j then MvPowerSeries.coeff d f else 0 := by
  unfold X
  rw [MvPowerSeries.coeff_monomial_mul]
  by_cases h : Finsupp.single j 1 ≤ d
  · rw [if_pos h, one_mul, divideTail_coeff, add_tsub_cancel_of_le h]
  · rw [if_neg h]
    have hn : chosen d ≠ j := fun hJ =>
      h (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr (hJ ▸ chosen_nonzero hd)))
    rw [if_neg hn]

theorem ordinary_coordinate_division (f : Ring3 K) (hf : constantCoeff f = 0) :
    f = X u * divideTail u f +
        X z * divideTail z f + X x * divideTail x f := by
  ext d
  by_cases hd : d = 0
  · subst d
    simp [MvPowerSeries.coeff_zero_eq_constantCoeff, hf]
  · simp only [map_add, coeff_X_tail _ _ _ hd]
    cases chosen d <;> simp

theorem divideTail_order (j : Axis) {f : Ring3 K} {n : ℕ}
    (hf : ((n+1:ℕ):ℕ∞) ≤ f.order) : (n:ℕ∞) ≤ (divideTail j f).order := by
  apply MvPowerSeries.nat_le_order
  intro d hd
  rw [divideTail_coeff]
  split
  · apply MvPowerSeries.coeff_of_lt_order
    simp only [Finsupp.degree_add,Finsupp.degree_single,Nat.cast_add,Nat.cast_one]
    exact (ENat.coe_lt_coe.mpr (show 1+d.degree < n+1 by omega)).trans_le hf
  · rfl

theorem ordinary_order {n : ℕ} {f : Ring3 K} (hf : (n:ℕ∞) ≤ f.order) : f ∈ m^n := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    have h0 : constantCoeff f = 0 := by
      rw [← MvPowerSeries.coeff_zero_eq_constantCoeff]
      apply MvPowerSeries.coeff_of_lt_order
      simpa only [Finsupp.degree_zero,Nat.cast_zero] using
        (lt_of_lt_of_le (show (0:ℕ∞) < ((n+1:ℕ):ℕ∞) from by exact_mod_cast Nat.succ_pos n) hf)
    have hs (j : Axis) : X j * divideTail j f ∈ m^(n+1) := by
      rw [pow_succ']
      exact Ideal.mul_mem_mul (coord j) (ih (divideTail_order j hf))
    rw [ordinary_coordinate_division f h0]
    exact Ideal.add_mem _ (Ideal.add_mem _ (hs u) (hs z)) (hs x)

theorem const_zero_in_ordinary {f : Ring3 K} (hf : f ∈ m) : constantCoeff f = 0 := by
  have h : m ≤ RingHom.ker constantCoeff := by
    rw [vars,Ideal.span_le]
    rintro a ⟨j,rfl⟩
    simp
  exact h hf

theorem order_ordinary {n : ℕ} {f : Ring3 K} (hf : f ∈ m^n) : (n:ℕ∞) ≤ f.order := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    rw [pow_succ] at hf
    refine Submodule.mul_induction_on (C := fun a : Ring3 K => (↑(n+1):ℕ∞) ≤ a.order) hf ?_ ?_
    · intro a ha b hb
      rw [Nat.cast_add,Nat.cast_one]
      have hb' : ((1:ℕ):ℕ∞) ≤ b.order := by
        apply MvPowerSeries.nat_le_order
        intro d hd
        have z : d = 0 := (Finsupp.degree_eq_zero_iff d).mp (by omega)
        rw [z,MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
        exact const_zero_in_ordinary hb
      rw [Nat.cast_one] at hb'
      apply le_trans (add_le_add (ih ha) hb')
      exact MvPowerSeries.le_order_mul
    · intro a b ha hb
      exact (le_min ha hb).trans MvPowerSeries.min_order_le_add

theorem mem_pow_iff_order {n : ℕ} {f : Ring3 K} :
    f ∈ m^n ↔ (n:ℕ∞) ≤ f.order := ⟨order_ordinary,ordinary_order⟩


theorem vars_iff {f : Ring3 K} : f ∈ vars K ↔ constantCoeff f = 0 := by
  refine ⟨const_zero_in_ordinary, fun h => ?_⟩
  rw [ordinary_coordinate_division f h]
  exact Ideal.add_mem _ (Ideal.add_mem _ (Ideal.mul_mem_right _ _ (coord u))
    (Ideal.mul_mem_right _ _ (coord z))) (Ideal.mul_mem_right _ _ (coord x))

theorem jet_iff {n : ℕ} {f : Ring3 K} :
    f ∈ (vars K)^n ↔ ∀ d : Multi, d.degree < n → MvPowerSeries.coeff d f = 0 :=
  ⟨fun h _ hd => MvPowerSeries.coeff_of_lt_order
      ((ENat.coe_lt_coe.mpr hd).trans_le (order_ordinary h)),
    fun h => ordinary_order (MvPowerSeries.nat_le_order h)⟩

#print axioms ordinary_coordinate_division
#print axioms vars_iff
#print axioms jet_iff
end HigherReconstruction.D5Contact.Formal.Geometry.GenericChart

