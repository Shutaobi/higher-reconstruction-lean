import D5ActualCentralMcKayD5AmbientDuValMonicStep
import Mathlib.RingTheory.MvPowerSeries.Order

/-! The native auxiliary filtration counts the actual u and z
coordinates and gives x weight zero. Shifting or reading x=0 does
not decrease this filtration. -/
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetCentralEquation
open ENat
universe u
variable (K : Type u) [Field K]
local notation "P" => Chart.Ring3 K

def originalD5AmbientUZWeight : Chart.Axis → ℕ
  | .x => 0
  | .u => 1
  | .z => 1

noncomputable abbrev originalD5AmbientUZOrder (f : P) : ℕ∞ :=
  MvPowerSeries.weightedOrder originalD5AmbientUZWeight f

def originalD5AmbientUZBelowZero (k : ℕ) (f : P) : Prop :=
  ∀ d : Chart.Axis →₀ ℕ, Finsupp.weight originalD5AmbientUZWeight d < k →
    MvPowerSeries.coeff (R := K) d f = 0

theorem originalD5AmbientUZWeight_add_x (d : Chart.Axis →₀ ℕ) :
    Finsupp.weight originalD5AmbientUZWeight (d + Finsupp.single Chart.Axis.x 1) =
      Finsupp.weight originalD5AmbientUZWeight d := by
  simp only [map_add, Finsupp.weight_single, originalD5AmbientUZWeight, smul_zero, add_zero]

theorem originalD5AmbientUZBelowZero_of_order (k : ℕ) (f : P)
    (h : (k : ℕ∞) ≤ originalD5AmbientUZOrder K f) : originalD5AmbientUZBelowZero K k f := by
  intro d hd
  exact MvPowerSeries.coeff_eq_zero_of_lt_weightedOrder originalD5AmbientUZWeight
    ((ENat.coe_lt_coe.mpr hd).trans_le h)

theorem originalD5AmbientUZOrder_of_belowZero (k : ℕ) (f : P)
    (h : originalD5AmbientUZBelowZero K k f) : (k : ℕ∞) ≤ originalD5AmbientUZOrder K f :=
  MvPowerSeries.nat_le_weightedOrder originalD5AmbientUZWeight h

theorem originalD5AmbientUZOrder_X (j : Chart.Axis) :
    originalD5AmbientUZOrder K (MvPowerSeries.X j) = ((originalD5AmbientUZWeight j : ℕ) : ℕ∞) := by
  change MvPowerSeries.weightedOrder originalD5AmbientUZWeight
    (MvPowerSeries.monomial (Finsupp.single j 1) (1 : K)) = _
  rw [MvPowerSeries.weightedOrder_monomial_of_ne_zero originalD5AmbientUZWeight
      (d := Finsupp.single j 1) (one_ne_zero : (1 : K) ≠ 0),
    Finsupp.weight_single, one_smul]

theorem originalD5AmbientUZBelowZero_zeroRead_x (k : ℕ) (f : P)
    (h : originalD5AmbientUZBelowZero K k f) :
    originalD5AmbientUZBelowZero K k (originalD5AmbientAxisZeroRead K Chart.Axis.x f) := by
  intro e he
  simp only [originalD5AmbientAxisZeroRead_coeff, h e he, ite_self]

theorem originalD5AmbientUZBelowZero_shift_x (k : ℕ) (f : P)
    (h : originalD5AmbientUZBelowZero K k f) :
    originalD5AmbientUZBelowZero K k (originalD5AmbientAxisShift K Chart.Axis.x f) := by
  intro e he
  rw [originalD5AmbientAxisShift_coeff]
  exact h _ (by rwa [originalD5AmbientUZWeight_add_x])

theorem originalD5AmbientUZBelowZero_shiftTwo (k : ℕ) (f : P)
    (h : originalD5AmbientUZBelowZero K k f) :
    originalD5AmbientUZBelowZero K k (originalD5AmbientXShiftTwo K f) :=
  originalD5AmbientUZBelowZero_shift_x K k _
    (originalD5AmbientUZBelowZero_shift_x K k f h)

#print axioms originalD5AmbientUZOrder_X
#print axioms originalD5AmbientUZBelowZero_zeroRead_x
#print axioms originalD5AmbientUZBelowZero_shiftTwo
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetCentralEquation
