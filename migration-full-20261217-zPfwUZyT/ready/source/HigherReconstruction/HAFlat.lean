import HigherReconstruction.HAMod

/-!
# Regularity of positive cochains after disk and flat completion
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Cech.Time
open scoped TensorProduct
universe u
variable {R A P Q L W : Type u} [CommRing R]
  [AddCommGroup A] [Module R A] [AddCommGroup P] [Module R P]
  [AddCommGroup Q] [Module R Q] [AddCommGroup L] [Module R L]
  [AddCommGroup W] [Module R W]
set_option maxHeartbeats 1200000



variable {B O D : Type u} [CommRing B] [CommRing O] [CommRing D]

theorem extended [Algebra B O] [Module B A] [Module.Flat B A]
    (t : O) (r : Function.Injective (t * ·)) :
    Regular t (O ⊗[B] A) := by
  let u : O →ₗ[B] O := (LinearMap.mul O O t).restrictScalars B
  have inj : Function.Injective (u.rTensor A) :=
    Module.Flat.rTensor_preserves_injective_linearMap u r
  have h (x : O ⊗[B] A) : u.rTensor A x = t • x := by
    induction x using TensorProduct.induction_on with
    | zero => rw [map_zero,smul_zero]
    | add a b ha hb => rw [map_add,ha,hb,smul_add]
    | tmul a b => rw [LinearMap.rTensor_tmul,TensorProduct.smul_tmul']; rfl
  exact fun x y e => inj (by rw [h,h];exact e)

omit [Module R A] in
theorem completed [Algebra D R] [Module.Flat D R] [Module D A] (t : D)
    (r : Regular t A) : Regular (algebraMap D R t) (R ⊗[D] A) := by
  let u : A →ₗ[D] A := LinearMap.lsmul D A t
  have inj : Function.Injective (u.lTensor R) :=
    Module.Flat.lTensor_preserves_injective_linearMap u r
  have h (x : R ⊗[D] A) : u.lTensor R x = algebraMap D R t • x := by
    induction x using TensorProduct.induction_on with
    | zero => rw [map_zero,smul_zero]
    | add a b ha hb => rw [map_add,ha,hb,smul_add]
    | tmul a b =>
      rw [LinearMap.lTensor_tmul,IsScalarTower.algebraMap_smul,←TensorProduct.tmul_smul]
      rfl
  exact fun x y e => inj (by rw [h,h];exact e)

#print axioms extended
#print axioms completed

end HigherReconstruction.D5Contact.Formal.Geometry.Cech.Time

