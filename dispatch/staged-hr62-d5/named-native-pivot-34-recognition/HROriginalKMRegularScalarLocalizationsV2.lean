import Mathlib.RingTheory.Localization.Away.Basic

/-! A fixed regular multiplier stays regular after any ring
localization. Its own principal localization is injective. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMRegularScalarLocalizations
universe u v

theorem mul_injective_localization {R : Type u} {L : Type v}
    [CommRing R] [CommRing L] [Algebra R L] (M : Submonoid R) [IsLocalization M L]
    (d : R) (hd : Function.Injective (fun z : R => d * z)) :
    Function.Injective (fun z : L => algebraMap R L d * z) := by
  intro x y he
  obtain ⟨a, b, m, ha, hb⟩ := IsLocalization.surj₂ (M := M) (S := L) x y
  have h : algebraMap R L (d * a) = algebraMap R L (d * b) := by
    simp only [map_mul, ← ha, ← hb, ← mul_assoc, he]
  obtain ⟨n, hn⟩ := (IsLocalization.eq_iff_exists M L).mp h
  have h' : (n : R) * a = (n : R) * b := by
    apply hd
    calc
      d * ((n : R) * a) = (n : R) * (d * a) := by ac_rfl
      _ = (n : R) * (d * b) := hn
      _ = d * ((n : R) * b) := by ac_rfl
  have hl := (IsLocalization.eq_iff_exists M L).mpr ⟨n, h'⟩
  exact (IsLocalization.map_units L m).mul_left_inj.mp (ha.trans (hl.trans hb.symm))

theorem away_injective_of_mul_injective {R : Type u} [CommRing R]
    (d : R) (hd : Function.Injective (fun z : R => d * z)) :
    Function.Injective (algebraMap R (Localization.Away d)) := by
  have hreg : d ∈ nonZeroDivisors R := mem_nonZeroDivisors_iff_right.mpr fun z h =>
    hd ((mul_comm d z).trans (h.trans (mul_zero d).symm))
  exact IsLocalization.injective (S := Localization.Away d) (Submonoid.powers_le.mpr hreg)

#print axioms mul_injective_localization
#print axioms away_injective_of_mul_injective
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMRegularScalarLocalizations
