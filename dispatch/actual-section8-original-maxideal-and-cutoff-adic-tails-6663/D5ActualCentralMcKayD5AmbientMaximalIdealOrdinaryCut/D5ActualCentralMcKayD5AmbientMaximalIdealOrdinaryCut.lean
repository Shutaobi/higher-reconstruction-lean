import D5ActualCentralMcKayD5AmbientAxisBelowZero
import D5ActualCentralMcKayD5AmbientAxisThreeFactors
import Mathlib.RingTheory.MvPowerSeries.Inverse
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Defs

/-! A series with no terms of degree below k is in the kth power of
the actual maximal ideal of the original three-variable ambient ring.
The proof is finite algebraic factorization followed by induction. -/
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetCentralEquation
universe u
variable (K : Type u) [Field K]
local notation "P" => Chart.Ring3 K
local notation "I₀" => IsLocalRing.maximalIdeal (Chart.Ring3 K)

theorem originalD5AmbientAxisX_mem_maximalIdeal (j : Chart.Axis) :
    (MvPowerSeries.X j : P) ∈ I₀ := by
  change ¬ IsUnit (MvPowerSeries.X j : P)
  intro h
  have h' := h.map (MvPowerSeries.constantCoeff (σ := Chart.Axis) (R := K))
  rw [MvPowerSeries.constantCoeff_X] at h'
  exact not_isUnit_zero h'

theorem originalD5Ambient_mem_maximalIdeal_pow_of_belowZero (k : ℕ) (f : P)
    (hf : originalD5AmbientBelowZero K k f) : f ∈ I₀ ^ k := by
  induction k generalizing f with
  | zero => simp
  | succ k ih =>
    let fx : P := originalD5AmbientAxisZeroRead K Chart.Axis.x f
    let fux : P := originalD5AmbientAxisZeroRead K Chart.Axis.u fx
    have hfx : originalD5AmbientBelowZero K (k + 1) fx :=
      originalD5AmbientAxisZeroRead_belowZero K Chart.Axis.x (k + 1) f hf
    have hfux : originalD5AmbientBelowZero K (k + 1) fux :=
      originalD5AmbientAxisZeroRead_belowZero K Chart.Axis.u (k + 1) fx hfx
    have h0 : MvPowerSeries.coeff (R := K) (0 : Chart.Axis →₀ ℕ) f = 0 := hf 0 (by simp)
    have hx : originalD5AmbientAxisShift K Chart.Axis.x f ∈ I₀ ^ k :=
      ih _ (originalD5AmbientAxisShift_belowZero K Chart.Axis.x k f hf)
    have hu : originalD5AmbientAxisShift K Chart.Axis.u fx ∈ I₀ ^ k :=
      ih _ (originalD5AmbientAxisShift_belowZero K Chart.Axis.u k fx hfx)
    have hz : originalD5AmbientAxisShift K Chart.Axis.z fux ∈ I₀ ^ k :=
      ih _ (originalD5AmbientAxisShift_belowZero K Chart.Axis.z k fux hfux)
    rw [pow_succ', originalD5AmbientAxisThreeFactors K f h0]
    exact add_mem (Ideal.mul_mem_mul (originalD5AmbientAxisX_mem_maximalIdeal K Chart.Axis.x) hx)
      (add_mem (Ideal.mul_mem_mul (originalD5AmbientAxisX_mem_maximalIdeal K Chart.Axis.u) hu)
        (Ideal.mul_mem_mul (originalD5AmbientAxisX_mem_maximalIdeal K Chart.Axis.z) hz))

#print axioms originalD5AmbientAxisX_mem_maximalIdeal
#print axioms originalD5Ambient_mem_maximalIdeal_pow_of_belowZero
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetCentralEquation
