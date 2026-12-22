import D5ActualCentralMcKayD5AmbientDuValUZFiltration

/-! A concrete stable sum on the same original ambient ring. A
coefficient is read at its u-plus-z weight plus one; no completeness
or closed-ideal assertion is needed. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetCentralEquation
open scoped BigOperators
universe u
variable (K : Type u) [Field K]
local notation "P" => Chart.Ring3 K
local notation "W" => originalD5AmbientUZWeight

def originalD5AmbientUZFiniteCut (g : ℕ → P) (N : ℕ) : P := ∑ n ∈ Finset.range N, g n

theorem originalD5AmbientUZFiniteCut_coeff_stable (g : ℕ → P)
    (hg : ∀ n, originalD5AmbientUZBelowZero K n (g n))
    (e : Chart.Axis →₀ ℕ) {D E : ℕ} (hD : Finsupp.weight W e < D) (hDE : D ≤ E) :
    MvPowerSeries.coeff (R := K) e (originalD5AmbientUZFiniteCut K g D) =
      MvPowerSeries.coeff (R := K) e (originalD5AmbientUZFiniteCut K g E) := by
  simp only [originalD5AmbientUZFiniteCut, map_sum]
  apply Finset.sum_subset (Finset.range_subset_range.2 hDE)
  intro n _ hn
  have hDn : D ≤ n := le_of_not_gt (fun hh => hn (Finset.mem_range.2 hh))
  exact hg n e (hD.trans_le hDn)

def originalD5AmbientUZStableSum (g : ℕ → P) : P :=
  fun e : Chart.Axis →₀ ℕ =>
    MvPowerSeries.coeff (R := K) e (originalD5AmbientUZFiniteCut K g (Finsupp.weight W e + 1))

theorem originalD5AmbientUZStableSum_coeff_eq_finiteCut (g : ℕ → P)
    (hg : ∀ n, originalD5AmbientUZBelowZero K n (g n))
    (e : Chart.Axis →₀ ℕ) {N : ℕ} (hN : Finsupp.weight W e < N) :
    MvPowerSeries.coeff (R := K) e (originalD5AmbientUZStableSum K g) =
      MvPowerSeries.coeff (R := K) e (originalD5AmbientUZFiniteCut K g N) :=
  originalD5AmbientUZFiniteCut_coeff_stable K g hg e (Nat.lt_succ_self _) (Nat.succ_le_of_lt hN)

#print axioms originalD5AmbientUZFiniteCut_coeff_stable
#print axioms originalD5AmbientUZStableSum_coeff_eq_finiteCut
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetCentralEquation
end
