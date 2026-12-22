import HigherReconstruction.D5GeoSqrt

/-!
# Square roots of each nonvanishing factor

Over a field closed under taking square roots all the required
leading coefficients exist. We only use a square root of the
specified nonzero constant term, never a chosen series inverse.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry

open GenericDoubleRoot
variable {K : Type*} [Field K] [CharZero K] {L : Type*} [Field L]

namespace Lift

variable (h₂ : (2:L) ≠ 0) (roots : ∀ y : L, ∃ z : L, z^2 = y)
include h₂ roots

theorem linear (y : L) (hy : y ≠ 0) :
    ∃ s : (PowerSeries L)ˣ, (s : PowerSeries L)^2 = PowerSeries.C y + PowerSeries.X := by
  obtain ⟨b,hb⟩ := roots y
  have bn : b ≠ 0 := by
    intro z
    rw [z,zero_pow (by decide : 2 ≠ 0)] at hb
    exact hy hb.symm
  have hs : IsUnit (root b) := by
    apply MvPowerSeries.isUnit_iff_constantCoeff.mpr
    change IsUnit (PowerSeries.constantCoeff (root b))
    simp only [root,map_add,map_mul,PowerSeries.constantCoeff_C,PowerSeries.constantCoeff_X,
      zero_mul,add_zero]
    exact isUnit_iff_ne_zero.mpr bn
  obtain ⟨s,hs⟩ := hs
  exact ⟨s,by rw [hs,root_square b (mul_ne_zero h₂ bn),hb]⟩

theorem shifted (y z : L) (h : y ≠ z) :
    ∃ s : (PowerSeries L)ˣ, (s : PowerSeries L)^2 =
      PowerSeries.C y + PowerSeries.X - PowerSeries.C z := by
  obtain ⟨s,hs⟩ := linear h₂ roots (y-z) (sub_ne_zero.mpr h)
  exact ⟨s,by rw [hs,map_sub]; ring⟩

end Lift

end HigherReconstruction.D5Contact.Formal.Geometry
