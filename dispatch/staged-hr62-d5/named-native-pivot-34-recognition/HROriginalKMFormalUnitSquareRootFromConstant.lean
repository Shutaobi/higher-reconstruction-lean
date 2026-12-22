import HigherReconstruction.D5GeoSqrt
import Mathlib.RingTheory.MvPowerSeries.Substitution

/-! A square root of the constant term lifts to an actual formal
series square root via the already verified triangular recurrence,
substituted at the zero-constant tail of the series. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMGenericGeometry
open GenericDoubleRoot
universe u
variable {K : Type u} [Field K] [CharZero K]

theorem formalUnit_sqrt_of_square_constant (a : Base K) (ha : PowerSeries.constantCoeff a ≠ 0)
    (b : K) (hb : b^2 = PowerSeries.constantCoeff a) :
    ∃ z : (Base K)ˣ, (z : Base K)^2 = a := by
  have hbn : b ≠ 0 := by
    intro h
    rw [h, zero_pow (by decide : 2 ≠ 0)] at hb
    exact ha hb.symm
  let tail : Unit → Base K := fun _ => a - PowerSeries.C (PowerSeries.constantCoeff a)
  have ht : MvPowerSeries.HasSubst tail := by
    apply MvPowerSeries.hasSubst_of_constantCoeff_zero
    intro i
    change PowerSeries.constantCoeff (a - PowerSeries.C (PowerSeries.constantCoeff a)) = 0
    rw [map_sub, PowerSeries.constantCoeff_C, sub_self]
  let φ : Base K →ₐ[K] Base K := MvPowerSeries.substAlgHom ht
  have hc : φ (PowerSeries.C (b^2)) = PowerSeries.C (b^2) := φ.commutes _
  have hx : φ PowerSeries.X = a - PowerSeries.C (PowerSeries.constantCoeff a) :=
    MvPowerSeries.substAlgHom_X ht ()
  let z : Base K := φ (Lift.root b)
  have hz : z^2 = a := by
    have h := congrArg φ (Lift.root_square b (mul_ne_zero (by norm_num) hbn))
    change φ (Lift.root b ^ 2) = φ (PowerSeries.C (b^2) + PowerSeries.X) at h
    rw [map_pow, map_add, hc, hx, hb] at h
    exact h.trans (by ring)
  have hconst : PowerSeries.constantCoeff z ≠ 0 := by
    intro h
    have h' := congrArg (PowerSeries.constantCoeff (R := K)) hz
    rw [map_pow, h, zero_pow (by decide : 2 ≠ 0)] at h'
    exact ha h'.symm
  obtain ⟨w, hw⟩ := MvPowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hconst)
  exact ⟨w, (congrArg (fun s : Base K => s ^ 2) hw).trans hz⟩

#print axioms formalUnit_sqrt_of_square_constant
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMGenericGeometry
