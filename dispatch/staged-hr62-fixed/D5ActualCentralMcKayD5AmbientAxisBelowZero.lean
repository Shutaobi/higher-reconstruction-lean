import D5ActualCentralMcKayD5AmbientAxisCoefficientSplit
import Mathlib.Data.Finsupp.Weight

/-! The exact native zero-coordinate read preserves an ordinary
degree cutoff, and division of the positive part lowers it by one. -/
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetCentralEquation
universe u
variable (K : Type u) [Field K]
local notation "P" => Chart.Ring3 K

def originalD5AmbientBelowZero (k : ℕ) (f : P) : Prop :=
  ∀ e : Chart.Axis →₀ ℕ, Finsupp.degree e < k → MvPowerSeries.coeff (R := K) e f = 0

theorem originalD5AmbientAxisZeroRead_belowZero (j : Chart.Axis) (k : ℕ) (f : P)
    (hf : originalD5AmbientBelowZero K k f) :
    originalD5AmbientBelowZero K k (originalD5AmbientAxisZeroRead K j f) := by
  intro e he
  simp only [originalD5AmbientAxisZeroRead_coeff, hf e he, ite_self]

theorem originalD5AmbientAxisShift_belowZero (j : Chart.Axis) (k : ℕ) (f : P)
    (hf : originalD5AmbientBelowZero K (k + 1) f) :
    originalD5AmbientBelowZero K k (originalD5AmbientAxisShift K j f) := by
  intro e he
  rw [originalD5AmbientAxisShift_coeff]
  apply hf
  simpa only [Finsupp.degree_add, Finsupp.degree_single] using Nat.add_lt_add_right he 1

#print axioms originalD5AmbientAxisZeroRead_belowZero
#print axioms originalD5AmbientAxisShift_belowZero
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetCentralEquation
