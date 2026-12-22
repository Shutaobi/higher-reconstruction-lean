import HROriginalKMD5ActualGenericSingularLocusSingleton
import HROriginalKMRegularLocalTransport
import Mathlib.Data.Fin.VecNotation

/-! The reduced original singular section is the one-dimensional
regular formal disk, not a finite-type claim about Spec K[[t]]→Spec K.
This proves it on the actual K[[t]] by its two primes and its single
original parameter t. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetSingularAxis
open GenericDoubleRoot Singular
open HigherReconstruction.D5Contact.HROriginalRegularitySemantics
universe u
variable (K : Type u) [Field K]

theorem originalFormalSingularDisk_maximal_eq_span_time :
    IsLocalRing.maximalIdeal (Base K) = Ideal.span {(PowerSeries.X : Base K)} := by
  ext a
  rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff]
  constructor
  · intro h
    by_contra hn
    exact (IsLocalRing.notMem_maximalIdeal.mpr
      (MvPowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hn))) h
  · intro h
    by_contra hn
    exact (isUnit_iff_ne_zero.mp
      (MvPowerSeries.isUnit_iff_constantCoeff.mp (IsLocalRing.notMem_maximalIdeal.mp hn))) h

private theorem originalFormalSingularDisk_maximal_ne_bot :
    IsLocalRing.maximalIdeal (Base K) ≠ ⊥ := by
  intro h
  have hm : (PowerSeries.X : Base K) ∈ IsLocalRing.maximalIdeal (Base K) := by
    rw [originalFormalSingularDisk_maximal_eq_span_time K]
    exact Ideal.subset_span (Set.mem_singleton _)
  rw [h] at hm
  change (PowerSeries.X : Base K) = 0 at hm
  exact PowerSeries.X_ne_zero hm

theorem originalFormalSingularDisk_prime_cases (p : Ideal (Base K)) [p.IsPrime] :
    p = ⊥ ∨ p = IsLocalRing.maximalIdeal (Base K) := by
  by_cases h : PowerSeries.X ∈ p
  · right
    refine le_antisymm (IsLocalRing.le_maximalIdeal (show p.IsPrime from inferInstance).ne_top) ?_
    rw [originalFormalSingularDisk_maximal_eq_span_time K, Ideal.span_singleton_le_iff_mem]
    exact h
  · exact Or.inl (originalFormalDiskPrime_eq_bot_away_time p h)

theorem originalFormalSingularDisk_dimension_one : KrullDimensionExactly (Base K) 1 := by
  let m := IsLocalRing.maximalIdeal (Base K)
  have hm : m ≠ ⊥ := originalFormalSingularDisk_maximal_ne_bot K
  let f : Fin 2 → Ideal (Base K) := ![⊥, m]
  refine ⟨⟨f, ?_, ?_⟩, ?_⟩
  · apply (Fin.strictMono_iff_lt_succ (n := 1)).mpr
    intro j
    fin_cases j
    exact lt_of_le_of_ne bot_le hm.symm
  · intro j
    fin_cases j
    · change (⊥ : Ideal (Base K)).IsPrime
      refine ⟨bot_ne_top, ?_⟩
      intro x y h
      change x * y = 0 at h
      exact mul_eq_zero.mp h
    · exact (IsLocalRing.maximalIdeal.isMaximal (Base K)).isPrime
  · intro n hn
    by_contra h
    have hn' : 2 ≤ n := by omega
    obtain ⟨p, hp, hpPrime⟩ := hn
    let a : Fin (n + 1) := ⟨0, by omega⟩
    let b : Fin (n + 1) := ⟨1, by omega⟩
    let d : Fin (n + 1) := ⟨2, by omega⟩
    have hab : p a < p b := hp (show a.val < b.val from Nat.zero_lt_succ 0)
    have hbd : p b < p d := hp (show b.val < d.val from Nat.lt_succ_self 1)
    letI : (p b).IsPrime := hpPrime b
    rcases originalFormalSingularDisk_prime_cases K (p b) with hbot | hmax
    · rw [hbot] at hab
      exact (not_lt_of_ge bot_le) hab
    · rw [hmax] at hbd
      exact (not_lt_of_ge (IsLocalRing.le_maximalIdeal (hpPrime d).ne_top)) hbd

theorem originalFormalSingularDisk_regular :
    RegularLocalRingByDimension (Base K) := by
  refine ⟨disk_noetherian, 1, originalFormalSingularDisk_dimension_one K, ?_⟩
  refine ⟨⟨fun _ => PowerSeries.X, ?_⟩, ?_⟩
  · have hr : Set.range (fun _ : Fin 1 => (PowerSeries.X : Base K)) = {PowerSeries.X} := by
      ext x
      change (∃ j : Fin 1, PowerSeries.X = x) ↔ x ∈ ({PowerSeries.X} : Set (Base K))
      rw [Set.mem_singleton_iff]
      exact ⟨fun ⟨_, h⟩ => h.symm, fun h => ⟨0, h.symm⟩⟩
    rw [hr, originalFormalSingularDisk_maximal_eq_span_time K]
  · intro n a ha
    by_contra h
    have hn : n = 0 := by omega
    subst n
    have hr : Set.range a = ∅ := by
      apply Set.Subset.antisymm
      · rintro x ⟨j, _⟩
        exact Fin.elim0 j
      · exact Set.empty_subset _
    rw [hr, Ideal.span_empty] at ha
    exact originalFormalSingularDisk_maximal_ne_bot K ha.symm

#print axioms originalFormalSingularDisk_maximal_eq_span_time
#print axioms originalFormalSingularDisk_prime_cases
#print axioms originalFormalSingularDisk_dimension_one
#print axioms originalFormalSingularDisk_regular
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetSingularAxis
