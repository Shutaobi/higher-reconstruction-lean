import D5ActualCentralMcKayD5AmbientUZStableSum
import D5ActualCentralMcKayD5AmbientDuValMonicIterBounds
import D5ActualCentralMcKayD5AmbientDuValXLinearSupport

/-! The two actual series of the original finite telescope, and the
literal coefficientwise compatibility with their finite cuts. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetCentralEquation
universe u
variable (K : Type u) [Field K]
local notation "P" => Chart.Ring3 K
local notation "W" => originalD5AmbientUZWeight

def originalD5AmbientDuValRemainderSeries (f : P) : P :=
  originalD5AmbientUZStableSum K
    (fun n => originalD5AmbientXLinearPart K (originalD5AmbientDuValMonicIter K f n))

def originalD5AmbientDuValQuotientSeries (f : P) : P :=
  originalD5AmbientUZStableSum K
    (fun n => originalD5AmbientXShiftTwo K (originalD5AmbientDuValMonicIter K f n))

theorem originalD5AmbientDuValRemainderSeries_coeff_cut (f : P) (e : Chart.Axis →₀ ℕ)
    {N : ℕ} (hN : Finsupp.weight W e < N) :
    MvPowerSeries.coeff (R := K) e (originalD5AmbientDuValRemainderSeries K f) =
      MvPowerSeries.coeff (R := K) e (originalD5AmbientDuValRemainderCut K f N) :=
  originalD5AmbientUZStableSum_coeff_eq_finiteCut K _
    (originalD5AmbientDuValRemainderFamily_UZBelowZero K f) e hN

theorem originalD5AmbientDuValQuotientSeries_coeff_cut (f : P) (e : Chart.Axis →₀ ℕ)
    {N : ℕ} (hN : Finsupp.weight W e < N) :
    MvPowerSeries.coeff (R := K) e (originalD5AmbientDuValQuotientSeries K f) =
      MvPowerSeries.coeff (R := K) e (originalD5AmbientDuValQuotientCut K f N) :=
  originalD5AmbientUZStableSum_coeff_eq_finiteCut K _
    (originalD5AmbientDuValQuotientFamily_UZBelowZero K f) e hN

theorem originalD5AmbientDuValRemainderSeries_coeff_zero_of_one_lt_x (f : P)
    (e : Chart.Axis →₀ ℕ) (he : 1 < e Chart.Axis.x) :
    MvPowerSeries.coeff (R := K) e (originalD5AmbientDuValRemainderSeries K f) = 0 := by
  rw [originalD5AmbientDuValRemainderSeries_coeff_cut K f e (Nat.lt_succ_self _),
    originalD5AmbientDuValRemainderCut, map_sum]
  exact Finset.sum_eq_zero fun n _ =>
    originalD5AmbientXLinearPart_coeff_zero_of_one_lt_x K (originalD5AmbientDuValMonicIter K f n) e he

#print axioms originalD5AmbientDuValRemainderSeries_coeff_cut
#print axioms originalD5AmbientDuValQuotientSeries_coeff_cut
#print axioms originalD5AmbientDuValRemainderSeries_coeff_zero_of_one_lt_x
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetCentralEquation
end
