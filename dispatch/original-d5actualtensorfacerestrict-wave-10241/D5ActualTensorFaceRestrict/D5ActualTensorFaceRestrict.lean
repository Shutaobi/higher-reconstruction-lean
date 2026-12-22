import Mathlib.RingTheory.IsTensorProduct

/-! Given a genuinely commuting square of section rings and a
restriction of the old sections that is semilinear over the old ring
arrow, the tensor restriction is semilinear over the new ring arrow.
The data here will be filled by the original nonreduced finite windows. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open scoped TensorProduct
universe u
variable {R S R' S' M M' : Type u}
variable [CommRing R] [CommRing S] [CommRing R'] [CommRing S']
variable [Algebra R S] [Algebra R' S']
variable [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R' M']
variable (a : R →+* R') (b : S →+* S') (r : M →+ M')
variable (square : ∀ t : R, algebraMap R' S' (a t) = b (algebraMap R S t))
variable (semi : ∀ (t : R) (x : M), r (t • x) = a t • r x)

private def nativeActualTensorFaceGenerator :
    letI : Module R (S' ⊗[R'] M') :=
      Module.compHom (S' ⊗[R'] M') (b.comp (algebraMap R S))
    M →ₗ[R] (S' ⊗[R'] M') := by
  letI : Module R (S' ⊗[R'] M') :=
    Module.compHom (S' ⊗[R'] M') (b.comp (algebraMap R S))
  refine
    { toFun := fun x => (1 : S') ⊗ₜ[R'] r x
      map_add' := fun x y => by rw [map_add, TensorProduct.tmul_add]
      map_smul' := ?_ }
  intro t x
  change (1 : S') ⊗ₜ[R'] r (t • x) =
    b (algebraMap R S t) • ((1 : S') ⊗ₜ[R'] r x)
  rw [semi, ← TensorProduct.smul_tmul, Algebra.smul_def, square,
    TensorProduct.smul_tmul', smul_eq_mul]

def nativeActualTensorFaceRestrict :
    letI : Module S (S' ⊗[R'] M') := Module.compHom (S' ⊗[R'] M') b
    (S ⊗[R] M) →ₗ[S] (S' ⊗[R'] M') := by
  let P := S' ⊗[R'] M'
  letI : Module S P := Module.compHom P b
  letI : Module R P := Module.compHom P (b.comp (algebraMap R S))
  letI : IsScalarTower R S P := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  let g : M →ₗ[R] P := nativeActualTensorFaceGenerator a b r square semi
  exact TensorProduct.AlgebraTensorModule.lift (LinearMap.toSpanSingleton S (M →ₗ[R] P) g)

theorem nativeActualTensorFaceRestrict_tmul (s : S) (x : M) :
    letI : Module S (S' ⊗[R'] M') := Module.compHom (S' ⊗[R'] M') b
    nativeActualTensorFaceRestrict a b r square semi (s ⊗ₜ[R] x) =
      b s ⊗ₜ[R'] r x := by
  let P := S' ⊗[R'] M'
  letI : Module S P := Module.compHom P b
  letI : Module R P := Module.compHom P (b.comp (algebraMap R S))
  letI : IsScalarTower R S P := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  let g : M →ₗ[R] P := nativeActualTensorFaceGenerator a b r square semi
  change TensorProduct.AlgebraTensorModule.lift (LinearMap.toSpanSingleton S (M →ₗ[R] P) g)
    (s ⊗ₜ[R] x) = _
  rw [TensorProduct.AlgebraTensorModule.lift_tmul]
  change b s • ((1 : S') ⊗ₜ[R'] r x) = _
  rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]

#print axioms nativeActualTensorFaceRestrict
#print axioms nativeActualTensorFaceRestrict_tmul
end HigherReconstruction.D5ActualAffine
end
