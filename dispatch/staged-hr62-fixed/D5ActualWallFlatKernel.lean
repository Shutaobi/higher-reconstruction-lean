import D5ActualTensorPureOfFlatQuotient

/-! Short exactness with flat middle and right terms gives a flat
kernel, and a tensor-exact row for every scalar module. -/
noncomputable section
open scoped TensorProduct
namespace HigherReconstruction.D5ActualWallFlatCech
universe u
variable {R A B C : Type u} [CommRing R]
  [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
  (i : A →ₗ[R] B) (p : B →ₗ[R] C)
variable [hC : Module.Flat R C]

include hC in
theorem actualTensor_shortExact_of_flatQuotient
    (hi : Function.Injective i) (hex : Function.Exact i p) (hp : Function.Surjective p)
    (M : Type u) [AddCommGroup M] [Module R M] :
    Function.Injective (i.rTensor M) ∧ Function.Exact (i.rTensor M) (p.rTensor M) ∧
      Function.Surjective (p.rTensor M) :=
  ⟨actualTensor_injective_of_flatQuotient i p hi hex hp M, _root_.rTensor_exact M hex hp,
    LinearMap.rTensor_surjective M hp⟩

variable [hB : Module.Flat R B]

include hB hC in
theorem actualFlat_of_flat_shortExact
    (hi : Function.Injective i) (hex : Function.Exact i p) (hp : Function.Surjective p) :
    Module.Flat R A := by
  apply Module.Flat.iff_lTensor_preserves_injective_linearMap.mpr
  intro P Q _ _ _ _ f hf
  have hiP := actualTensor_injective_of_flatQuotient i p hi hex hp P
  have hfB : Function.Injective (f.lTensor B) := Module.Flat.lTensor_preserves_injective_linearMap f hf
  intro a b hab
  apply hiP
  apply hfB
  rw [← actualTensor_ladder i f a, ← actualTensor_ladder i f b, hab]

#print axioms actualTensor_shortExact_of_flatQuotient
#print axioms actualFlat_of_flat_shortExact
end HigherReconstruction.D5ActualWallFlatCech
end
