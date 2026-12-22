import Mathlib.RingTheory.Flat.Basic

/-! Injectivity of multiplication by a scalar already on the original
affine arc term persists after actual flat contraction completion.
No assumption that the completed chart ring is a domain is made. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open scoped TensorProduct
universe u
theorem actualScalar_injective_after_flat_tensor
    {D R A : Type u} [CommRing D] [CommRing R] [Algebra D R]
    [AddCommGroup A] [Module D A] [Module.Flat D R]
    (d : D) (h : Function.Injective (fun x : A => d • x)) :
    Function.Injective (fun x : R ⊗[D] A => algebraMap D R d • x) := by
  let v : A →ₗ[D] A :=
    { toFun := fun z => d • z
      map_add' := fun x y => smul_add d x y
      map_smul' := fun b z => by
        change d • (b • z) = b • (d • z)
        rw [← mul_smul, ← mul_smul, mul_comm d b] }
  have hv : Function.Injective v := h
  have hvv : Function.Injective (v.lTensor R) :=
    Module.Flat.lTensor_preserves_injective_linearMap v hv
  have scalar (z : R ⊗[D] A) :
      v.lTensor R z = algebraMap D R d • z := by
    induction z using TensorProduct.induction_on with
    | zero => simp only [map_zero, smul_zero]
    | add x y hx hy => simp only [map_add, smul_add, hx, hy]
    | tmul a x =>
        rw [LinearMap.lTensor_tmul, TensorProduct.smul_tmul']
        change a ⊗ₜ[D] (d • x) = ((algebraMap D R d) * a) ⊗ₜ[D] x
        rw [← TensorProduct.smul_tmul, Algebra.smul_def]
  intro x y e
  apply hvv
  rw [scalar, scalar]
  exact e

#print axioms actualScalar_injective_after_flat_tensor
end HigherReconstruction.D5ActualAffine
end
