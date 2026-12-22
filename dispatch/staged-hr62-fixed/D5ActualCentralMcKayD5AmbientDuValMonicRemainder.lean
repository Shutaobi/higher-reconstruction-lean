import D5ActualCentralMcKayD5AmbientDuValMonicSeries

/-! Assemble the original monic remainder identity by the finite
coefficient window of multiplication. It holds inside Chart.Ring3
without assuming a completeness equivalence or ideal closedness. -/
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetCentralEquation
universe u
variable (K : Type u) [Field K]
local notation "P" => Chart.Ring3 K
local notation "W" => originalD5AmbientUZWeight
local notation "q" => Ideal.Quotient.mk (originalD5DuValIdeal K)

private theorem originalD5AmbientUZWeight_le_of_le {d e : Chart.Axis →₀ ℕ} (h : d ≤ e) :
    Finsupp.weight W d ≤ Finsupp.weight W e := by
  obtain ⟨t, ht⟩ := exists_add_of_le h
  rw [ht, map_add]
  exact Nat.le_add_right _ _

private theorem originalD5AmbientCoeff_mul_right_congr_window (a b c : P) (e : Chart.Axis →₀ ℕ)
    (h : ∀ d ≤ e, MvPowerSeries.coeff (R := K) d b = MvPowerSeries.coeff (R := K) d c) :
    MvPowerSeries.coeff (R := K) e (a * b) = MvPowerSeries.coeff (R := K) e (a * c) := by
  classical
  simp only [MvPowerSeries.coeff_mul]
  apply Finset.sum_congr rfl
  intro d hd
  rw [h d.2 (Finset.antidiagonal.snd_le hd)]

theorem originalD5AmbientDuValMonicSeries_decomposition (f : P) :
    f = originalD5AmbientDuValRemainderSeries K f +
      originalD5DuValEquation K * originalD5AmbientDuValQuotientSeries K f := by
  apply MvPowerSeries.ext
  intro e
  let N := Finsupp.weight W e + 1
  have hN : Finsupp.weight W e < N := Nat.lt_succ_self _
  have hr := originalD5AmbientDuValRemainderSeries_coeff_cut K f e hN
  have hq :
      MvPowerSeries.coeff (R := K) e
        (originalD5DuValEquation K * originalD5AmbientDuValQuotientSeries K f) =
      MvPowerSeries.coeff (R := K) e
        (originalD5DuValEquation K * originalD5AmbientDuValQuotientCut K f N) := by
    apply originalD5AmbientCoeff_mul_right_congr_window K
    intro d hd
    exact originalD5AmbientDuValQuotientSeries_coeff_cut K f d
      ((originalD5AmbientUZWeight_le_of_le hd).trans_lt hN)
  have hz := originalD5AmbientDuValMonicIter_UZBelowZero K f N e hN
  calc
    _ = MvPowerSeries.coeff (R := K) e
        (originalD5AmbientDuValRemainderCut K f N +
          originalD5DuValEquation K * originalD5AmbientDuValQuotientCut K f N +
          originalD5AmbientDuValMonicIter K f N) :=
      congrArg (fun g : P => MvPowerSeries.coeff (R := K) e g)
        (originalD5AmbientDuValMonicCut_decomposition K f N)
    _ = _ := by
      simp only [map_add, hz, add_zero]
      rw [← hr, ← hq]

theorem originalD5AmbientDuValRemainderSeries_quot (f : P) :
    q f = q (originalD5AmbientDuValRemainderSeries K f) := by
  have h : q (originalD5DuValEquation K) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (Set.mem_singleton _))
  calc
    _ = q (originalD5AmbientDuValRemainderSeries K f +
        originalD5DuValEquation K * originalD5AmbientDuValQuotientSeries K f) :=
      congrArg (fun g : P => q g) (originalD5AmbientDuValMonicSeries_decomposition K f)
    _ = _ := by rw [map_add, map_mul, h, zero_mul, add_zero]

#print axioms originalD5AmbientDuValMonicSeries_decomposition
#print axioms originalD5AmbientDuValRemainderSeries_quot
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetCentralEquation
