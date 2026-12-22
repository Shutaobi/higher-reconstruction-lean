import D5ActualLocalizationFlatBasic

/-! Multiplication by a regular scalar stays injective on an actual
localization, with arbitrary denominators and no ring-domain assumption. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
universe u v
variable {R : Type u} [CommRing R] {A : Type v} [CommRing A] [Algebra R A]

theorem actualLocalization_mul_injective_of_mul_injective
    (S : Submonoid R) [IsLocalization S A] (b : R)
    (hb : Function.Injective (fun x : R => b * x)) :
    Function.Injective (fun x : A => algebraMap R A b * x) := by
  let f := algebraMap R A
  intro x y e
  apply sub_eq_zero.mp
  let z := x-y
  have hz : f b * z = 0 := by
    change f b * (x - y) = 0
    rw [mul_sub]
    exact sub_eq_zero.mpr e
  obtain ⟨⟨a, s⟩, hza⟩ := IsLocalization.surj S z
  have hfa : f (b*a) = f 0 := by
    calc
      _ = f b * (z * f s) := by rw [map_mul, hza]
      _ = (f b * z) * f s := (mul_assoc _ _ _).symm
      _ = f 0 := by rw [hz, zero_mul, map_zero]
  obtain ⟨q, hq⟩ := (IsLocalization.eq_iff_exists S A).mp hfa
  have hqa : (q : R) * a = 0 := hb (by
    calc
      b * ((q : R) * a) = (q : R) * (b*a) := by rw [mul_left_comm]
      _ = (q : R) * 0 := hq
      _ = b * 0 := by rw [mul_zero,mul_zero])
  have hqa' : f q * f a = f q * 0 := by
    rw [← map_mul, hqa, map_zero, mul_zero]
  have ha : f a = 0 := (IsLocalization.map_units A q).mul_right_inj.mp hqa'
  have hs : z * f s = 0 * f s := hza.trans (ha.trans (zero_mul _).symm)
  exact (IsLocalization.map_units A s).mul_left_inj.mp hs

#print axioms actualLocalization_mul_injective_of_mul_injective
end HigherReconstruction.D5ActualAffine
end
