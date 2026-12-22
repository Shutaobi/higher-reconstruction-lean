import D5ActualCentralMcKayD5AmbientOrbitCutoffLimit
import Mathlib.RingTheory.MvPowerSeries.PiTopology

/-! Coefficient-product convergence in the actual ambient ring.
This does not assert an adic topology comparison or continuity of the
original substitution. -/
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetCentralEquation
open Filter
open scoped Topology MvPowerSeries.WithPiTopology
universe u
variable (K : Type u) [Field K]

theorem originalD5AmbientOrbitCutoff_tendsto [TopologicalSpace K]
    (i : K) (s : D5McKayUpperRing K) :
    Tendsto (originalD5AmbientOrbitCutoff K i s) atTop
      (𝓝 (originalD5AmbientOrbitCutoffLimit K i s)) := by
  rw [MvPowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto]
  intro e
  apply tendsto_atTop_of_eventually_const (i₀ := Finsupp.weight originalD5AmbientOrbitWeight e)
  intro D hD
  exact originalD5AmbientOrbitCutoff_coeff_eq_limit K i s e hD

theorem originalD5AmbientOrbitCutoff_cauchy [UniformSpace K]
    (i : K) (s : D5McKayUpperRing K) :
    CauchySeq (originalD5AmbientOrbitCutoff K i s) :=
  (originalD5AmbientOrbitCutoff_tendsto K i s).cauchySeq

omit [Field K] in
theorem originalD5AmbientOrbitChartRing_pi_complete [UniformSpace K] [CompleteSpace K] :
    CompleteSpace (Chart.Ring3 K) :=
  inferInstanceAs (CompleteSpace (MvPowerSeries Chart.Axis K))

#print axioms originalD5AmbientOrbitCutoff_tendsto
#print axioms originalD5AmbientOrbitCutoff_cauchy
#print axioms originalD5AmbientOrbitChartRing_pi_complete
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetCentralEquation
