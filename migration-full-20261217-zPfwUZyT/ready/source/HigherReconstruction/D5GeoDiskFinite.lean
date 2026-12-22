import HigherReconstruction.D5GeoAffine
import Mathlib.RingTheory.MvPowerSeries.Inverse
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Noetherianity for the affine disk model

In the disk every nonzero ideal contains a least power of t. This avoids
any assumption on excellence or Noetherianity of the formal hypersurface.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry
namespace Affine
open GenericDoubleRoot Weyl Singular
variable {K : Type*} [Field K]

open PowerSeries

theorem power_mem {I : Ideal (Base K)} {a : Base K} (ha : a ∈ I) (hn : a ≠ 0) :
    X ^ a.order.toNat ∈ I := by
  have hu : IsUnit (divXPowOrder a) := by
    apply MvPowerSeries.isUnit_iff_constantCoeff.mpr
    exact isUnit_iff_ne_zero.mpr (mt constantCoeff_divXPowOrder_eq_zero_iff.mp hn)
  apply (Ideal.mul_unit_mem_iff_mem I hu).mp
  rwa [X_pow_order_mul_divXPowOrder]

theorem disk_noetherian : IsNoetherianRing (Base K) := by
  classical
  rw [isNoetherianRing_iff_ideal_fg]
  intro I
  by_cases h : I = ⊥
  · rw [h];exact Submodule.fg_bot
  obtain ⟨a,ha,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  have ex : ∃ n : ℕ, X ^ n ∈ I := ⟨_,power_mem ha hne⟩
  have eq : I = Ideal.span {X ^ Nat.find ex} := by
    apply le_antisymm
    · intro b hb
      by_cases hz : b = 0
      · rw [hz];exact Ideal.zero_mem _
      apply Ideal.mem_span_singleton.mpr
      exact dvd_trans (pow_dvd_pow X (Nat.find_min' ex (power_mem hb hz))) X_pow_order_dvd
    · exact I.span_singleton_le_iff_mem.mpr (Nat.find_spec ex)
  rw [eq]
  exact Submodule.fg_span_singleton _

theorem surface_noetherian (c : K) : IsNoetherianRing (Surface c) := by
  letI : IsNoetherianRing (Base K) := disk_noetherian
  exact isNoetherianRing_of_surjective (Poly K) (Surface c) (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective

end Affine

end HigherReconstruction.D5Contact.Formal.Geometry
