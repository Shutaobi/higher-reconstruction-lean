import HigherReconstruction.D5GeoArc
import Mathlib.RingTheory.MvPowerSeries.Inverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Factor the same five marked disk roots by the literal square of t.
Their leading constants give exact units, before specializing to a
prime or to any arc-chart ring; the three positive pair sums and all
differences of distinct roots keep their sign/mark. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalWireOffRootFactors
open Weyl Singular
universe u
variable {K : Type u} [Field K]

private def extraCore (c : K) (a b d e f : ℤ) : PowerSeries K :=
  arcCore PowerSeries.C PowerSeries.X a +
    PowerSeries.C c * PowerSeries.X ^ 5 *
      ((arcCore PowerSeries.C PowerSeries.X b * arcCore PowerSeries.C PowerSeries.X d) *
        (arcCore PowerSeries.C PowerSeries.X e * arcCore PowerSeries.C PowerSeries.X f))

def actualDiskCore (c : K) : Fin 5 → PowerSeries K :=
  ![extraCore c 1 (-1) 2 3 4, extraCore c (-1) 1 2 3 4, extraCore c 2 1 (-1) 3 4,
    extraCore c 3 1 (-1) 2 4, extraCore c 4 1 (-1) 2 3]

theorem actualDiskRoot_factor (c : K) (j : Fin 5) :
    diskArc c j = PowerSeries.X ^ 2 * actualDiskCore c j := by
  fin_cases j <;> rfl

private theorem extraCore_const (c : K) (a b d e f : ℤ) :
    PowerSeries.constantCoeff (extraCore c a b d e f) = (a : K) := by
  simp only [extraCore, map_add, map_mul, map_pow, PowerSeries.constantCoeff_X,
    zero_pow (by decide : (5 : ℕ) ≠ 0), PowerSeries.constantCoeff_C, mul_zero, zero_mul, add_zero]
  exact arcCore_const PowerSeries.X a PowerSeries.constantCoeff_X

theorem actualDiskCore_constant (c : K) (j : Fin 5) :
    PowerSeries.constantCoeff (actualDiskCore c j) = (α j : K) := by
  fin_cases j <;> exact extraCore_const c _ _ _ _ _

theorem actualDiskRoot_firstMirror [CharZero K] (c : K) :
    diskArc c 1 = -diskArc c 0 := by
  exact (Weyl.opposite c 1 0).mpr (Or.inr ⟨rfl, rfl⟩)

private theorem actualDiskCoreSum_unit (c : K) (i j : Fin 5)
    (hn : (α i : K) + (α j : K) ≠ 0) :
    IsUnit (actualDiskCore c i + actualDiskCore c j) := by
  apply MvPowerSeries.isUnit_iff_constantCoeff.mpr
  change IsUnit (PowerSeries.constantCoeff (actualDiskCore c i + actualDiskCore c j))
  rw [map_add, actualDiskCore_constant, actualDiskCore_constant]
  exact isUnit_iff_ne_zero.mpr hn

theorem actualDiskCore_posPairUnits [CharZero K] (c : K) :
    IsUnit (actualDiskCore c 2 + actualDiskCore c 3) ∧
    IsUnit (actualDiskCore c 3 + actualDiskCore c 4) ∧
    IsUnit (actualDiskCore c 4 + actualDiskCore c 2) := by
  refine ⟨actualDiskCoreSum_unit c 2 3 ?_, actualDiskCoreSum_unit c 3 4 ?_,
    actualDiskCoreSum_unit c 4 2 ?_⟩
  · have h₂ : α (2 : Fin 5) = 2 := by decide
    have h₃ : α (3 : Fin 5) = 3 := by decide
    rw [h₂, h₃]
    norm_num
  · have h₃ : α (3 : Fin 5) = 3 := by decide
    have h₄ : α (4 : Fin 5) = 4 := by decide
    rw [h₃, h₄]
    norm_num
  · have h₄ : α (4 : Fin 5) = 4 := by decide
    have h₂ : α (2 : Fin 5) = 2 := by decide
    rw [h₄, h₂]
    norm_num

theorem actualDiskCore_difference_unit [CharZero K] (c : K) (j k : Fin 5)
    (h : j ≠ k) : IsUnit (actualDiskCore c j - actualDiskCore c k) := by
  apply MvPowerSeries.isUnit_iff_constantCoeff.mpr
  change IsUnit (PowerSeries.constantCoeff (actualDiskCore c j - actualDiskCore c k))
  rw [map_sub, actualDiskCore_constant, actualDiskCore_constant]
  exact isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr
    (fun he => α_distinct j k h (Int.cast_injective he)))

#print axioms actualDiskRoot_factor
#print axioms actualDiskCore_constant
#print axioms actualDiskRoot_firstMirror
#print axioms actualDiskCore_posPairUnits
#print axioms actualDiskCore_difference_unit
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalWireOffRootFactors
