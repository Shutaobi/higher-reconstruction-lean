import D5ActualCentralMcKayD5AmbientMaximalIdealOrdinaryCut
import D5ActualCentralMcKayD5AmbientOrbitCutoffTailOrder
import D5ActualCentralMcKayD5AmbientOrbitCutoffLimit

/-! The exact ambient orbit cutoff and its named coefficientwise limit
agree modulo every actual lower maximal-ideal power eventually. -/
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetCentralEquation
open ENat
universe u
variable (K : Type u) [Field K]
local notation "P" => Chart.Ring3 K
local notation "I₀" => IsLocalRing.maximalIdeal (Chart.Ring3 K)

theorem originalD5Ambient_mem_maximalIdeal_pow_of_order (k : ℕ) (f : P)
    (h : (k : ℕ∞) ≤ MvPowerSeries.order f) : f ∈ I₀ ^ k := by
  apply originalD5Ambient_mem_maximalIdeal_pow_of_belowZero K k f
  intro e he
  exact MvPowerSeries.coeff_of_lt_order ((ENat.coe_lt_coe.mpr he).trans_le h)

theorem originalD5AmbientOrbitCutoff_tail_mem_maximalIdeal_pow (i : K)
    (s : D5McKayUpperRing K) (k : ℕ) {D E : ℕ} (hD : 8 * k ≤ D) (hDE : D ≤ E) :
    originalD5AmbientOrbitCutoff K i s E - originalD5AmbientOrbitCutoff K i s D ∈ I₀ ^ k :=
  originalD5Ambient_mem_maximalIdeal_pow_of_order K k _
    (originalD5AmbientOrbitCutoff_tail_order K i s k hD hDE)

theorem originalD5AmbientOrbitCutoff_limit_sub_mem_maximalIdeal_pow (i : K)
    (s : D5McKayUpperRing K) (k : ℕ) {D : ℕ} (hD : 8 * k ≤ D) :
    originalD5AmbientOrbitCutoffLimit K i s - originalD5AmbientOrbitCutoff K i s D ∈ I₀ ^ k := by
  apply originalD5Ambient_mem_maximalIdeal_pow_of_belowZero K k
  intro e he
  have hw : Finsupp.weight originalD5AmbientOrbitWeight e ≤ D :=
    ((originalD5AmbientOrbitWeight_le_eight_degree e).trans
      (Nat.mul_le_mul_left 8 he.le)).trans hD
  rw [map_sub, originalD5AmbientOrbitCutoff_coeff_eq_limit K i s e hw, sub_self]

#print axioms originalD5Ambient_mem_maximalIdeal_pow_of_order
#print axioms originalD5AmbientOrbitCutoff_tail_mem_maximalIdeal_pow
#print axioms originalD5AmbientOrbitCutoff_limit_sub_mem_maximalIdeal_pow
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetCentralEquation
