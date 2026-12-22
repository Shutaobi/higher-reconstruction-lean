import D5ActualCentralMcKayD5AmbientOrbitCutoffCoeffStable
import D5ActualCentralMcKayD5AmbientOrbitOrdinaryWeight

/-! Ordinary-order bound on the actual cutoff tail in Chart.Ring3. -/
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetCentralEquation
open ENat
universe u
variable (K : Type u) [Field K]

theorem originalD5AmbientOrbitCutoff_tail_order (i : K) (s : D5McKayUpperRing K)
    (k : ℕ) {D E : ℕ} (hD : 8 * k ≤ D) (hDE : D ≤ E) :
    (k : ℕ∞) ≤ MvPowerSeries.order
      (originalD5AmbientOrbitCutoff K i s E - originalD5AmbientOrbitCutoff K i s D) := by
  apply MvPowerSeries.nat_le_order
  intro e he
  have hweight : Finsupp.weight originalD5AmbientOrbitWeight e ≤ D :=
    ((originalD5AmbientOrbitWeight_le_eight_degree e).trans
      (Nat.mul_le_mul_left 8 he.le)).trans hD
  have hr := originalD5AmbientOrbitCutoff_coeff_stable K i s e hweight hDE
  rw [map_sub, hr, sub_self]

#print axioms originalD5AmbientOrbitCutoff_tail_order
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetCentralEquation
