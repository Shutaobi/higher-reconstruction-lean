import D5ActualCentralMcKayD5AmbientAxisCoefficientSplit

/-! Three exact coordinate splits on the original ambient ring.
Their final remainder is its actual constant coefficient. -/
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetCentralEquation
universe u
variable (K : Type u) [Field K]
local notation "P" => Chart.Ring3 K
local notation "cut" => originalD5AmbientAxisZeroRead K
local notation "shift" => originalD5AmbientAxisShift K

theorem originalD5AmbientAllAxesZeroRead_eq_zero (f : P)
    (hzero : MvPowerSeries.coeff (R := K) (0 : Chart.Axis →₀ ℕ) f = 0) :
    cut Chart.Axis.z (cut Chart.Axis.u (cut Chart.Axis.x f)) = 0 := by
  apply MvPowerSeries.ext
  intro e
  simp only [originalD5AmbientAxisZeroRead_coeff, MvPowerSeries.coeff_zero]
  by_cases hz : e Chart.Axis.z = 0
  · rw [if_pos hz]
    by_cases hu : e Chart.Axis.u = 0
    · rw [if_pos hu]
      by_cases hx : e Chart.Axis.x = 0
      · rw [if_pos hx]
        have he : e = 0 := by
          apply Finsupp.ext
          intro j
          cases j <;> simp [hx, hu, hz]
        simpa only [he] using hzero
      · rw [if_neg hx]
    · rw [if_neg hu]
  · rw [if_neg hz]

theorem originalD5AmbientAxisThreeFactors (f : P)
    (hzero : MvPowerSeries.coeff (R := K) (0 : Chart.Axis →₀ ℕ) f = 0) :
    f = (MvPowerSeries.X Chart.Axis.x : P) * shift Chart.Axis.x f +
      ((MvPowerSeries.X Chart.Axis.u : P) * shift Chart.Axis.u (cut Chart.Axis.x f) +
        (MvPowerSeries.X Chart.Axis.z : P) * shift Chart.Axis.z (cut Chart.Axis.u (cut Chart.Axis.x f))) := by
  let fx : P := cut Chart.Axis.x f
  let fux : P := cut Chart.Axis.u fx
  let tx : P := (MvPowerSeries.X Chart.Axis.x : P) * shift Chart.Axis.x f
  let tu : P := (MvPowerSeries.X Chart.Axis.u : P) * shift Chart.Axis.u fx
  have hlast : cut Chart.Axis.z fux = 0 :=
    originalD5AmbientAllAxesZeroRead_eq_zero K f hzero
  have hz : fux = (MvPowerSeries.X Chart.Axis.z : P) * shift Chart.Axis.z fux :=
    (originalD5AmbientAxisSplit K Chart.Axis.z fux).trans (by rw [hlast, add_zero])
  have hu : fx = tu + fux := originalD5AmbientAxisSplit K Chart.Axis.u fx
  have hx : f = tx + fx := originalD5AmbientAxisSplit K Chart.Axis.x f
  exact hx.trans (congrArg (fun b : P => tx + b)
    (hu.trans (congrArg (fun b : P => tu + b) hz)))

#print axioms originalD5AmbientAllAxesZeroRead_eq_zero
#print axioms originalD5AmbientAxisThreeFactors
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetCentralEquation
