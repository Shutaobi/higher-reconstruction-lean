import HigherReconstruction.HHBarDiscSum
import Mathlib.RingTheory.MvPowerSeries.Inverse
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Defs
noncomputable section
namespace HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarDesuspension
  HigherReconstruction.HHBarMap HigherReconstruction.BarMarked
set_option linter.unusedSectionVars false
set_option maxHeartbeats 650000
variable {k A B C : Type*} [Field k]
    {d : Bool} {g : A → ℤ} {h : B → ℤ} {p q i n : ℤ}

/-! m³ is enough for the three low components of h to vanish.
The next argument uses no convergence or finite determinacy statements. -/

namespace Smith
variable {I : Type*} [Fintype I] [DecidableEq I] {j : ℕ}
    {h : MvPowerSeries I k} {m : List A → Letters k A} {θ : I → Letters k A}

theorem ideal_order (h₀ : h ∈ IsLocalRing.maximalIdeal (MvPowerSeries I k) ^ j) :
    (j:ENat) ≤ h.order := by
  induction j generalizing h with
  | zero => simp
  | succ j ih =>
    rw [pow_succ] at h₀
    refine Submodule.mul_induction_on
      (C:=fun a : MvPowerSeries I k => ((j+1:ℕ):ENat) ≤ a.order) h₀ ?_ ?_
    · intro a ha b hb
      have e : (1:ENat) ≤ b.order := by
        apply MvPowerSeries.nat_le_order (n:=1)
        intro d hd
        have z := (Finsupp.degree_eq_zero_iff d).mp (by omega)
        rw [z,MvPowerSeries.coeff_zero_eq_constantCoeff]
        change ¬IsUnit b at hb
        rwa [MvPowerSeries.isUnit_iff_constantCoeff,isUnit_iff_ne_zero,not_not] at hb
      rw [Nat.cast_add,Nat.cast_one]
      exact (add_le_add (ih ha) e).trans MvPowerSeries.le_order_mul
    · intro a b ha hb
      exact (le_min ha hb).trans MvPowerSeries.min_order_le_add

theorem cubic (h₀ : h ∈ IsLocalRing.maximalIdeal (MvPowerSeries I k) ^ 3)
    (α : I →₀ ℕ) (e : α.degree < 3) : MvPowerSeries.coeff α h = 0 := by
  apply MvPowerSeries.coeff_of_lt_order
  exact lt_of_lt_of_le (by exact_mod_cast e) (ideal_order h₀)

theorem lower_vanish [CharZero k] (hm : ∀ a, m [a] = 0)
    (h : ∀ i j, taylor m (inputs θ [i,j]) + taylor m (inputs θ [j,i]) = 0)
    (α : I →₀ ℕ) (e : α.degree < 3) (b : A) :
    MvPowerSeries.coeff α (disc m θ b) = 0 := by
  change MvPowerSeries.coeff α (term m θ b α.degree) = _
  rcases (show α.degree = 0 ∨ α.degree = 1 ∨ α.degree = 2 by omega) with a|a|a
  · rw [a,term_zero,map_zero]
  · rw [a,term_one hm,map_zero]
  · rw [a,second h,map_zero]

end Smith

#print axioms Smith.cubic
#print axioms Smith.lower_vanish
end HigherReconstruction.Characteristic.Unfold
