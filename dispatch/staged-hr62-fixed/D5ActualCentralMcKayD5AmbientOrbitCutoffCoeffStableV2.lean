import D5ActualCentralMcKayD5AmbientOrbitCutoffTermWeight
import D5ActualCentralMcKayD5UpperOrbitCutoffIndexGrowth

/-! A named coefficient of the original finite ambient cutoff already
stabilizes once the cutoff reaches that coefficient's own weight. -/
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetCentralEquation
universe u
variable (K : Type u) [Field K]

theorem originalD5AmbientOrbitCutoff_coeff_stable (i : K) (s : D5McKayUpperRing K)
    (e : Chart.Axis →₀ ℕ) {D E : ℕ}
    (hweight : Finsupp.weight originalD5AmbientOrbitWeight e ≤ D) (hDE : D ≤ E) :
    MvPowerSeries.coeff («R» := K) e (originalD5AmbientOrbitCutoff K i s D) =
      MvPowerSeries.coeff («R» := K) e (originalD5AmbientOrbitCutoff K i s E) := by
  simp only [originalD5AmbientOrbitCutoff, map_add, map_sum]
  apply congrArg₂ (fun a b : K => a + b)
  · apply Finset.sum_subset (originalD5UpperDiagonalThrough_mono hDE)
    intro m _ hm
    exact originalD5AmbientOrbitDiagonalTerm_coeff_zero K s e m
      (hweight.trans_lt (originalD5UpperDiagonalThrough_notMem_weight_gt hm))
  · apply Finset.sum_subset (originalD5UpperPairThrough_mono hDE)
    intro p hp_E hp_D
    exact originalD5AmbientOrbitPairTerm_coeff_zero K i s e p
      (hweight.trans_lt (originalD5UpperPairThrough_notMem_weight_gt hp_E hp_D))

#print axioms originalD5AmbientOrbitCutoff_coeff_stable
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetCentralEquation
