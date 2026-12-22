import D5ActualCentralMcKayD5SpinCoordinates
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors

/-! In the actual two-variable formal ring the two signed spin
factors are nonzero without any positivity or square-root assumption.
Their common-factor module maps can therefore cancel them. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.CentralMcKayD5
open MvPowerSeries (X C coeff)
universe u
variable (K : Type u) [Field K] (i : K)
local notation "B" => MvPowerSeries Bool K
local notation "a" => (X false : MvPowerSeries Bool K)
local notation "b" => (X true : MvPowerSeries Bool K)
local notation "j" => (C i : MvPowerSeries Bool K)

private def spinCoeffIndex : Bool →₀ ℕ := Finsupp.single false 3

private theorem spinCoeffIndex_ne : spinCoeffIndex ≠ Finsupp.single true 3 := by
  intro h
  have z := congrArg (fun x : Bool →₀ ℕ => x false) h
  simp [spinCoeffIndex] at z

private theorem spinCoeff_a (K : Type u) [Field K] :
    coeff spinCoeffIndex ((X false : MvPowerSeries Bool K) ^ 3) = (1 : K) := by
  rw [MvPowerSeries.X_pow_eq]
  exact MvPowerSeries.coeff_monomial_same spinCoeffIndex 1

private theorem spinCoeff_b (K : Type u) [Field K] :
    coeff spinCoeffIndex ((X true : MvPowerSeries Bool K) ^ 3) = (0 : K) := by
  rw [MvPowerSeries.X_pow_eq]
  exact MvPowerSeries.coeff_monomial_ne spinCoeffIndex_ne 1

theorem spinPlus_formal_nonzero : spinPlus a b j ≠ 0 := by
  have h : coeff spinCoeffIndex (spinPlus a b j) = (1 : K) := by
    rw [spinPlus, map_add, MvPowerSeries.coeff_C_mul, spinCoeff_a K, spinCoeff_b K, mul_zero, add_zero]
  intro z
  rw [z, map_zero] at h
  exact zero_ne_one h

theorem spinMinus_formal_nonzero : spinMinus a b j ≠ 0 := by
  have h : coeff spinCoeffIndex (spinMinus a b j) = (1 : K) := by
    rw [spinMinus, map_sub, MvPowerSeries.coeff_C_mul, spinCoeff_a K, spinCoeff_b K, mul_zero, sub_zero]
  intro z
  rw [z, map_zero] at h
  exact zero_ne_one h

private theorem formalSpin_mul_injective {d : B} (hd : d ≠ 0) :
    Function.Injective (fun x : B => d * x) := by
  intro x y h
  have h' : d * (x - y) = 0 := by change d * x = d * y at h
    rw [mul_sub, h, sub_self]
  exact sub_eq_zero.mp ((mul_eq_zero.mp h').resolve_left hd)

theorem spinPlus_formal_cancel : Function.Injective (fun v : B => spinPlus a b j * v) :=
  formalSpin_mul_injective K (spinPlus_formal_nonzero K i)

theorem spinMinus_formal_cancel : Function.Injective (fun v : B => spinMinus a b j * v) :=
  formalSpin_mul_injective K (spinMinus_formal_nonzero K i)

#print axioms spinPlus_formal_cancel
#print axioms spinMinus_formal_cancel
end HigherReconstruction.D5Contact.Formal.Geometry.CentralMcKayD5
end
