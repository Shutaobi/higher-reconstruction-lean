import Mathlib.RingTheory.TensorProduct.Basic

/-! Tensoring preserves split inclusions and retractions without any
flatness hypothesis. Conjugating their genuine projectors transports the
same split summand. These are linear statements, not abstract choices
of an isomorphic image. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open scoped TensorProduct
universe u
variable {B A : Type u} [CommRing B] [CommRing A] [Algebra B A]
variable {M N : Type u} [AddCommGroup M] [Module B M] [AddCommGroup N] [Module B N]

def nativeActualLeftTensorLinear (f : M →ₗ[B] N) : (A ⊗[B] M) →ₗ[A] (A ⊗[B] N) :=
  TensorProduct.AlgebraTensorModule.map (LinearMap.id (R:=A) (M:=A)) f

theorem nativeActualLeftTensorLinear_tmul (f : M →ₗ[B] N) (a : A) (x : M) :
    nativeActualLeftTensorLinear (A:=A) f (a ⊗ₜ[B] x) = a ⊗ₜ[B] f x := rfl

theorem nativeActualLeftTensorLinear_retract (i : M →ₗ[B] N) (p : N →ₗ[B] M)
    (split : ∀ x, p (i x) = x) (z : A ⊗[B] M) :
    nativeActualLeftTensorLinear (A:=A) p (nativeActualLeftTensorLinear (A:=A) i z) = z := by
  induction z using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero]
  | tmul a x => rw [nativeActualLeftTensorLinear_tmul, nativeActualLeftTensorLinear_tmul, split]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

section Linear
variable {V E V' E' : Type u} [AddCommGroup V] [Module A V] [AddCommGroup E] [Module A E]
variable [AddCommGroup V'] [Module A V'] [AddCommGroup E'] [Module A E']
variable (F : E ≃ₗ[A] E') (i : V →ₗ[A] E) (p : E →ₗ[A] V)
variable (i' : V' →ₗ[A] E') (p' : E' →ₗ[A] V')

def nativeActualConjugateRetractEquiv
    (split : ∀ x, p (i x) = x) (split' : ∀ y, p' (i' y) = y)
    (identifies : ∀ z, F (i (p z)) = i' (p' (F z))) : V ≃ₗ[A] V' where
  toLinearMap := p'.comp (F.toLinearMap.comp i)
  invFun := fun y => p (F.symm (i' y))
  left_inv x := by
    change p (F.symm (i' (p' (F (i x))))) = x
    rw [← identifies (i x), F.symm_apply_apply, split, split]
  right_inv y := by
    change p' (F (i (p (F.symm (i' y))))) = y
    rw [identifies (F.symm (i' y)), F.apply_symm_apply, split', split']

theorem nativeActualConjugateRetractEquiv_apply
    (split : ∀ x, p (i x) = x) (split' : ∀ y, p' (i' y) = y)
    (identifies : ∀ z, F (i (p z)) = i' (p' (F z))) (x : V) :
    nativeActualConjugateRetractEquiv F i p i' p' split split' identifies x = p' (F (i x)) := rfl

end Linear

#print axioms nativeActualLeftTensorLinear_tmul
#print axioms nativeActualLeftTensorLinear_retract
#print axioms nativeActualConjugateRetractEquiv
#print axioms nativeActualConjugateRetractEquiv_apply
end HigherReconstruction.D5ActualAffine
end
