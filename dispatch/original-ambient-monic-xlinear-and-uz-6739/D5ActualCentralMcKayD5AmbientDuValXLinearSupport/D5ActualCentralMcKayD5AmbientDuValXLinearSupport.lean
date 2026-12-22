import D5ActualCentralMcKayD5AmbientDuValMonicStep

/-! The literal two-step x-remainder has no coefficient of x-degree
at least two, on the original Chart.Axis itself. -/
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetCentralEquation
universe u
variable (K : Type u) [Field K]
local notation "P" => Chart.Ring3 K
local notation "Xx" => (MvPowerSeries.X Chart.Axis.x : Chart.Ring3 K)

theorem originalD5AmbientXLinearPart_coeff_zero_of_one_lt_x (f : P)
    (e : Chart.Axis →₀ ℕ) (h : 1 < e Chart.Axis.x) :
    MvPowerSeries.coeff (R := K) e (originalD5AmbientXLinearPart K f) = 0 := by
  let g := originalD5AmbientAxisZeroRead K Chart.Axis.x (originalD5AmbientAxisShift K Chart.Axis.x f)
  have h0 : e Chart.Axis.x ≠ 0 := by omega
  have h1 : Finsupp.single Chart.Axis.x (1 : ℕ) ≤ e :=
    Finsupp.single_le_iff.mpr (by omega)
  have hshift : (e - Finsupp.single Chart.Axis.x 1) Chart.Axis.x ≠ 0 := by
    rw [Finsupp.tsub_apply, Finsupp.single_eq_same]
    omega
  have hmul :
      MvPowerSeries.coeff (R := K) e (Xx * g) =
        if Finsupp.single Chart.Axis.x (1 : ℕ) ≤ e then
          (1 : K) * MvPowerSeries.coeff (R := K) (e - Finsupp.single Chart.Axis.x 1) g else 0 :=
    MvPowerSeries.coeff_monomial_mul e (Finsupp.single Chart.Axis.x 1) g 1
  have hg : MvPowerSeries.coeff (R := K) (e - Finsupp.single Chart.Axis.x 1) g = 0 := by
    simp only [g, originalD5AmbientAxisZeroRead_coeff, if_neg hshift]
  rw [originalD5AmbientXLinearPart, map_add, hmul, if_pos h1, one_mul, hg,
    originalD5AmbientAxisZeroRead_coeff, if_neg h0, zero_add]

#print axioms originalD5AmbientXLinearPart_coeff_zero_of_one_lt_x
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetCentralEquation
