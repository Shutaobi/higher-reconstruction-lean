import D5ActualCentralMcKayD5OriginalUpperRead

/-! Remove one actual lower coordinate by an exact series coefficient
split. No completeness or ideal-power comparison is used here. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetCentralEquation
universe u
variable (K : Type u) [Field K]
local notation "P" => Chart.Ring3 K

def originalD5AmbientAxisShift (j : Chart.Axis) (f : P) : P :=
  fun e : Chart.Axis →₀ ℕ => MvPowerSeries.coeff (R := K) (e + Finsupp.single j 1) f

def originalD5AmbientAxisZeroRead (j : Chart.Axis) (f : P) : P :=
  fun e : Chart.Axis →₀ ℕ => if e j = 0 then MvPowerSeries.coeff (R := K) e f else 0

theorem originalD5AmbientAxisShift_coeff (j : Chart.Axis) (f : P) (e : Chart.Axis →₀ ℕ) :
    MvPowerSeries.coeff (R := K) e (originalD5AmbientAxisShift K j f) =
      MvPowerSeries.coeff (R := K) (e + Finsupp.single j 1) f := rfl

theorem originalD5AmbientAxisZeroRead_coeff (j : Chart.Axis) (f : P) (e : Chart.Axis →₀ ℕ) :
    MvPowerSeries.coeff (R := K) e (originalD5AmbientAxisZeroRead K j f) =
      if e j = 0 then MvPowerSeries.coeff (R := K) e f else 0 := rfl

theorem originalD5AmbientAxisSplit (j : Chart.Axis) (f : P) :
    f = (MvPowerSeries.X j : P) * originalD5AmbientAxisShift K j f +
      originalD5AmbientAxisZeroRead K j f := by
  apply MvPowerSeries.ext
  intro e
  have hm :
      MvPowerSeries.coeff (R := K) e ((MvPowerSeries.X j : P) * originalD5AmbientAxisShift K j f) =
        if Finsupp.single j (1 : ℕ) ≤ e then
          (1 : K) * MvPowerSeries.coeff (R := K) (e - Finsupp.single j 1)
            (originalD5AmbientAxisShift K j f) else 0 :=
    MvPowerSeries.coeff_monomial_mul e (Finsupp.single j 1) (originalD5AmbientAxisShift K j f) 1
  rw [map_add, hm, originalD5AmbientAxisZeroRead_coeff, Finsupp.single_le_iff]
  by_cases h : e j = 0
  · simp [h]
  · rw [if_pos (Nat.one_le_iff_ne_zero.mpr h), if_neg h, one_mul, add_zero,
      originalD5AmbientAxisShift_coeff, Finsupp.sub_add_single_one_cancel h]

#print axioms originalD5AmbientAxisShift_coeff
#print axioms originalD5AmbientAxisZeroRead_coeff
#print axioms originalD5AmbientAxisSplit
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetCentralEquation
end
