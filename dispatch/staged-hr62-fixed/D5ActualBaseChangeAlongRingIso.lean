import D5ActualRelativeSectionUnit

/-! A bijective semilinear section map over the specified bijective
ring map is actual base change. This isolates the algebra used when
moving one and the same bundle along the geometric comparison iso. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open scoped TensorProduct
universe u
variable {R A M N : Type u} [CommRing R] [CommRing A] [Algebra R A]
variable [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N] [Module A N]
variable [IsScalarTower R A N]

theorem actualBaseChange_of_bijective_ring_map_and_sections
    (f : M →ₗ[R] N) (hr : Function.Bijective (algebraMap R A)) (hf : Function.Bijective f) :
    IsBaseChange A f := by
  let u : R ≃ₗ[R] A := LinearEquiv.ofBijective (Algebra.linearMap R A) hr
  let v : A ⊗[R] M ≃ₗ[R] M :=
    (TensorProduct.congr u.symm (LinearEquiv.refl R M)).trans (TensorProduct.lid R M)
  let k : A ⊗[R] M ≃ₗ[R] N := v.trans (LinearEquiv.ofBijective f hf)
  let e : A ⊗[R] M ≃ₗ[A] N :=
    { k.toAddEquiv with
      map_smul' := by
        intro a x
        obtain ⟨b, rfl⟩ := hr.surjective a
        change k ((algebraMap R A b) • x) = (algebraMap R A b) • k x
        rw [IsScalarTower.algebraMap_smul A b, IsScalarTower.algebraMap_smul A b]
        exact k.map_smul b x }
  have h1 : u.symm (1 : A) = 1 := u.injective ((u.apply_symm_apply 1).trans (map_one (algebraMap R A)).symm)
  apply IsBaseChange.of_equiv e
  intro x
  change f (((TensorProduct.congr u.symm (LinearEquiv.refl R M)).trans
    (TensorProduct.lid R M)) ((1 : A) ⊗ₜ[R] x)) = f x
  rw [LinearEquiv.trans_apply, TensorProduct.congr_tmul, TensorProduct.lid_tmul, h1,
    LinearEquiv.refl_apply, one_smul]

#print axioms actualBaseChange_of_bijective_ring_map_and_sections
end HigherReconstruction.D5ActualAffine
end
