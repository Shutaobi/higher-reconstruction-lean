import D5ActualCentralMcKayD5UpperKernelNormalizedSliceKeys

/-! In any one original weighted slice of an x-linear input, its
least nonzero b-address detects a single actual kernel contribution.
The exact substitution read cannot kill that slice by cancellation. -/
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetCentralEquation
universe u
variable (K : Type u) [Field K]
local notation "P" => Chart.Ring3 K
local notation "W" => originalD5AmbientOrbitWeight

def originalD5AmbientXNormalized (f : P) : Prop :=
  ∀ d : Chart.Axis →₀ ℕ, 1 < d Chart.Axis.x → MvPowerSeries.coeff (R := K) d f = 0

theorem originalD5McKayNormalizedSlice_coeff_zero_of_read_zero [CharZero K]
    (i : K) (hi : i ^ 2 = -1) (f : P) (hlin : originalD5AmbientXNormalized K f)
    (hF : originalD5McKayUpperAmbient K i f = 0) (N : ℕ) (d₀ : Chart.Axis →₀ ℕ)
    (hd₀ : Finsupp.weight W d₀ = N) : MvPowerSeries.coeff (R := K) d₀ f = 0 := by
  classical
  by_contra hn₀
  let good (m : ℕ) :=
    ∃ d : Chart.Axis →₀ ℕ, Finsupp.weight W d = N ∧
      MvPowerSeries.coeff (R := K) d f ≠ 0 ∧ 2 * d Chart.Axis.u + d Chart.Axis.x = m
  have hex : ∃ m : ℕ, good m := ⟨_, d₀, hd₀, hn₀, rfl⟩
  obtain ⟨d, hdN, hdf, hdb⟩ := Nat.find_spec hex
  let e : Bool →₀ ℕ := originalD5McKayUpperKernelLeadExponent d
  have hdx : d Chart.Axis.x ≤ 1 := le_of_not_gt (fun h => hdf (hlin d h))
  have hcoeff :
      MvPowerSeries.coeff (R := K) e (originalD5McKayUpperAmbient K i f) =
        MvPowerSeries.coeff (R := K) d f • originalD5McKayUpperCoeffKernel K i e d := by
    rw [originalD5McKayUpperAmbient_coeff_finsum]
    refine finsum_eq_single _ d ?_
    intro p hp
    by_cases hpf : MvPowerSeries.coeff (R := K) p f = 0
    · rw [hpf, zero_smul]
    by_cases hpk : originalD5McKayUpperCoeffKernel K i e p = 0
    · rw [hpk, smul_zero]
    have hpN : Finsupp.weight W p = N :=
      ((originalD5McKayUpperCoeffKernel_weight_eq K i e p hpk).symm.trans
        (originalD5McKayUpperKernelLeadExponent_weight d)).trans hdN
    have hmin : 2 * d Chart.Axis.u + d Chart.Axis.x ≤ 2 * p Chart.Axis.u + p Chart.Axis.x := by
      rw [hdb]
      exact Nat.find_min' hex ⟨p, hpN, hpf, rfl⟩
    have hpx : p Chart.Axis.x ≤ 1 := le_of_not_gt (fun h => hpf (hlin p h))
    exact (hp (originalD5McKayNormalizedSlice_competingIndex_eq K i d p hdx hpx hmin hpk)).elim
  have hdk : originalD5McKayUpperCoeffKernel K i e d ≠ 0 := by
    simpa only [e, originalD5McKayUpperCoeffKernel_at_lead] using
      originalD5McKayUpperKernelScale_ne_zero K i hi d
  have hzero : MvPowerSeries.coeff (R := K) e (originalD5McKayUpperAmbient K i f) = 0 := by
    rw [hF, map_zero]
  exact mul_ne_zero hdf hdk (hcoeff.symm.trans hzero)

#print axioms originalD5McKayNormalizedSlice_coeff_zero_of_read_zero
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetCentralEquation
