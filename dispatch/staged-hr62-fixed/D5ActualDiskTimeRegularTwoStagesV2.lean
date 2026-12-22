import Mathlib.RingTheory.Flat.Basic

/-! A nonzero-divisor in the disk remains regular on the literal
two-stage term. The first use of flatness is over the original
Cartan base, the second over the actual contraction Surface. Neither
step uses flatness of the disk over Cartan, nor of the contraction
over the disk. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open scoped TensorProduct
universe u

theorem nativeActualDiskScalar_injective_on_firstTensor
    {B O N : Type u} [CommRing B] [CommRing O] [Algebra B O]
    [AddCommGroup N] [Module B N] [Module.Flat B N]
    (t : O) (ht : Function.Injective (fun a : O => t * a)) :
    Function.Injective (fun x : O ⊗[B] N => t • x) := by
  let u : O →ₗ[B] O :=
    { toFun := fun a => t * a
      map_add' := fun x y => mul_add t x y
      map_smul' := fun b x => by
        change t * (b • x) = b • (t * x)
        rw [Algebra.smul_def, Algebra.smul_def, mul_left_comm t] }
  have hu : Function.Injective u := ht
  have huu : Function.Injective (u.lTensor N) :=
    Module.Flat.lTensor_preserves_injective_linearMap u hu
  let flip := TensorProduct.comm B O N
  have changeSide (z : O ⊗[B] N) : u.lTensor N (flip z) = flip (t • z) := by
    induction z using TensorProduct.induction_on with
    | zero => simp only [map_zero, smul_zero]
    | add x y hx hy => simp only [map_add, smul_add, hx, hy]
    | tmul a n =>
        simpa only [flip, TensorProduct.comm_tmul, LinearMap.lTensor_tmul, TensorProduct.smul_tmul']
          using (show (n ⊗ₜ[B] u a : N ⊗[B] O) = n ⊗ₜ[B] (t • a) from rfl)
  intro x y h
  apply flip.injective
  apply huu
  rw [changeSide, changeSide]
  exact congrArg flip h

theorem nativeActualDiskScalar_injective_after_contractionCompletion
    {B O D R N : Type u} [CommRing B] [CommRing O] [CommRing D] [CommRing R]
    [Algebra B O] [Algebra O D] [Algebra D R]
    [AddCommGroup N] [Module B N] [Module.Flat B N] [Module.Flat D R]
    [Module D (O ⊗[B] N)] [IsScalarTower O D (O ⊗[B] N)]
    (t : O) (ht : Function.Injective (fun a : O => t * a)) :
    Function.Injective (fun x : R ⊗[D] (O ⊗[B] N) =>
      algebraMap D R (algebraMap O D t) • x) := by
  let d := algebraMap O D t
  let v : (O ⊗[B] N) →ₗ[D] (O ⊗[B] N) :=
    { toFun := fun z => d • z
      map_add' := fun x y => smul_add d x y
      map_smul' := fun a z => by
        change d • (a • z) = a • (d • z)
        rw [← mul_smul, ← mul_smul, mul_comm d a] }
  have hv : Function.Injective v := by
    intro x y h
    apply nativeActualDiskScalar_injective_on_firstTensor (B:=B) (N:=N) t ht
    change d • x = d • y at h
    simpa only [d, IsScalarTower.algebraMap_smul D t] using h
  have hvv : Function.Injective (v.lTensor R) :=
    Module.Flat.lTensor_preserves_injective_linearMap v hv
  have scalar (z : R ⊗[D] (O ⊗[B] N)) :
      v.lTensor R z = algebraMap D R d • z := by
    induction z using TensorProduct.induction_on with
    | zero => simp only [map_zero, smul_zero]
    | add x y hx hy => simp only [map_add, smul_add, hx, hy]
    | tmul a x =>
        rw [LinearMap.lTensor_tmul, TensorProduct.smul_tmul']
        change a ⊗ₜ[D] (d • x) = ((algebraMap D R d) * a) ⊗ₜ[D] x
        rw [← TensorProduct.smul_tmul, Algebra.smul_def]
  intro x y h
  apply hvv
  rw [scalar, scalar]
  exact h

#print axioms nativeActualDiskScalar_injective_on_firstTensor
#print axioms nativeActualDiskScalar_injective_after_contractionCompletion
end HigherReconstruction.D5ActualAffine
end
