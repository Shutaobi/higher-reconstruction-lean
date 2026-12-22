import HigherReconstruction.FormalCoordinateErasure
import HigherReconstruction.FormalShiftDerivatives
import Mathlib.RingTheory.MvPowerSeries.Inverse
import Mathlib.Data.Nat.Factorial.Basic

/-! Formal Cauchy evolution by repeated application of an arbitrary operator.
There is no analytic or formal-convergence assumption in the construction:
each coefficient is computed by exactly one finite iteration. -/
noncomputable section
namespace HigherReconstruction.Characteristic.Flow
open MvPowerSeries FormalSeriesPartial FormalCoordinateErasure FormalShiftDerivatives

variable {k I : Type*} [Field k] [CharZero k] [DecidableEq I] (j : I)
local notation "S" => MvPowerSeries I k
local notation "dx" => coordDeriv (R:=k) j

omit [DecidableEq I] in
theorem all_coeff (P : Index I → Prop)
    (base : ∀ m, m j = 0 → P m)
    (step : ∀ m, P m → P (m + bump j)) : ∀ m, P m := by
  intro m
  generalize h : m j = n
  induction n generalizing m with
  | zero => exact base m h
  | succ n ih =>
    have e := tsub_add_cancel_of_le (can_drop (p:=m) (i:=j) (by omega))
    have c := congrArg (fun t : Index I => t j) e
    change (m-bump j+bump j) j = m j at c
    rw [Finsupp.add_apply,bump_here] at c
    exact e ▸ step (m-bump j) (ih _ (by omega))

def evolve (T : S → S) (f : S) : S :=
  fun m => ((m j).factorial : k)⁻¹ * coeff (m.erase j) (T^[m j] f)

omit [CharZero k] [DecidableEq I] in
theorem coeff_evolve (T : S → S) (f : S) (m : Index I) :
    coeff m (evolve j T f) =
      ((m j).factorial : k)⁻¹ * coeff (m.erase j) (T^[m j] f) := rfl

omit [CharZero k] in
theorem erase_evolve (T : S → S) (f : S) :
    erase {j} (evolve j T f) = erase {j} f := by
  apply MvPowerSeries.ext
  intro m
  rw [coeff_erase_single,coeff_erase_single]
  split_ifs with h
  · rw [coeff_evolve,h,Finsupp.erase_of_notMem_support (by simpa using h)]
    simp
  · rfl

omit [CharZero k] [DecidableEq I] in
theorem const_evolve (T : S → S) (f : S) :
    constantCoeff (evolve j T f) = constantCoeff f := by
  rw [← coeff_zero_eq_constantCoeff_apply,coeff_evolve]
  simp

theorem derivative_evolve (T : S → S) (f : S) :
    dx (evolve j T f) = evolve j T (T f) := by
  apply MvPowerSeries.ext
  intro m
  rw [coeff_partial,coeff_evolve,coeff_evolve,Finsupp.add_apply,bump_here,
      Finsupp.erase_add, bump, Finsupp.erase_single, add_zero, Function.iterate_succ_apply,
      Nat.factorial_succ,Nat.cast_mul,mul_inv_rev]
  have hn : ((m j + 1 : ℕ) : k) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [mul_comm ((m j).factorial : k)⁻¹,← mul_assoc,← mul_assoc,
      mul_inv_cancel₀ hn,one_mul]

omit [CharZero k] in
theorem derivative_erase (f : S) : dx (erase {j} f) = 0 := by
  apply MvPowerSeries.ext
  intro m
  rw [coeff_partial,coeff_erase_single,Finsupp.add_apply,bump_here,
      if_neg (Nat.succ_ne_zero _),mul_zero,map_zero]

omit [CharZero k] in
theorem erase_twice (f : S) : erase {j} (erase {j} f) = erase {j} f := by
  rw [← erase_insert,Finset.insert_eq_of_mem (Finset.mem_singleton_self _)]

/-- Coefficient-by-coefficient uniqueness for a family of solutions.
The index may range over all pairs of power series, e.g. to prove
multiplicativity by the product rule, without a convergence argument. -/
theorem unique {A : Type*} (u v : A → S)
    (base : ∀ a, erase {j} (u a) = erase {j} (v a))
    (step : ∀ m : Index I, (∀ a, coeff m (u a) = coeff m (v a)) →
       ∀ a, coeff m (dx (u a)) = coeff m (dx (v a))) :
    ∀ a, u a = v a := by
  suffices e : ∀ m : Index I, ∀ a, coeff m (u a) = coeff m (v a) from
    fun a => MvPowerSeries.ext fun m => e m a
  apply all_coeff j
  · intro m h a
    have e := congrArg (coeff m) (base a)
    rwa [coeff_erase_single,coeff_erase_single,if_pos h,if_pos h] at e
  · intro m h a
    have e := step m h a
    rw [coeff_partial,coeff_partial] at e
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)) e

#print axioms derivative_evolve
#print axioms unique
end HigherReconstruction.Characteristic.Flow
