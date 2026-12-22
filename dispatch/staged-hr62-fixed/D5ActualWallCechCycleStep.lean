import D5ActualWallFlatKernel

/-! The actual cycles of an exact linear cochain pair, with the map
onto the next cycles given by the actual differential. -/
noncomputable section
open scoped TensorProduct
namespace HigherReconstruction.D5ActualWallFlatCech
universe u
variable {R A B C : Type u} [CommRing R]
  [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
  (d : A →ₗ[R] B) (e : B →ₗ[R] C) (hex : Function.Exact d e)

def actualCycleToNext : A →ₗ[R] LinearMap.ker e :=
  d.codRestrict (LinearMap.ker e) (fun a => (hex (d a)).mpr ⟨a, rfl⟩)

theorem actualCycleToNext_surjective : Function.Surjective (actualCycleToNext d e hex) := by
  intro y
  obtain ⟨a, ha⟩ := (hex (y : B)).mp y.property
  exact ⟨a, Subtype.ext ha⟩

theorem actualCycleToNext_exact :
    Function.Exact (LinearMap.ker d).subtype (actualCycleToNext d e hex) := by
  intro a
  constructor
  · intro h
    refine ⟨⟨a, ?_⟩, rfl⟩
    exact congrArg Subtype.val h
  · rintro ⟨x, rfl⟩
    exact Subtype.ext x.property

theorem actualCycleToNext_factor :
    (LinearMap.ker e).subtype.comp (actualCycleToNext d e hex) = d := rfl

variable [hA : Module.Flat R A] [hZ : Module.Flat R (LinearMap.ker e)]

include hA hZ in
theorem actualCycleFlat_step : Module.Flat R (LinearMap.ker d) :=
  actualFlat_of_flat_shortExact (LinearMap.ker d).subtype (actualCycleToNext d e hex)
    (LinearMap.ker d).injective_subtype (actualCycleToNext_exact d e hex) (actualCycleToNext_surjective d e hex)

#print axioms actualCycleToNext_surjective
#print axioms actualCycleToNext_exact
#print axioms actualCycleToNext_factor
#print axioms actualCycleFlat_step
end HigherReconstruction.D5ActualWallFlatCech
end
