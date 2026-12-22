import D5ActualSplitTensorRetracts

/-! The canonical base-change algebra equivalence conjugates the
split marked-corner projector as soon as it carries the original
idempotent. Its restriction to that same split summand does not use
flatness of the coefficient change. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open scoped TensorProduct
universe u
variable {B A : Type u} [CommRing B] [CommRing A] [Algebra B A]
variable {E E' M M' : Type u} [Ring E] [Ring E'] [Algebra B E] [Algebra A E']
variable [AddCommGroup M] [Module B M] [AddCommGroup M'] [Module A M']
variable (F : (A ⊗[B] E) ≃ₐ[A] E')
variable (i : M →ₗ[B] E) (p : E →ₗ[B] M) (i' : M' →ₗ[A] E') (p' : E' →ₗ[A] M')
variable (e : E) (e' : E') (oldMark : ∀ x, i (p x) = e * x * e)
variable (newMark : ∀ y, i' (p' y) = e' * y * e')
variable (read : F ((1 : A) ⊗ₜ[B] e) = e')

include oldMark newMark read

theorem nativeActualCornerTensor_conjugate (z : A ⊗[B] E) :
    F (nativeActualLeftTensorLinear (A:=A) i (nativeActualLeftTensorLinear (A:=A) p z)) =
      i' (p' (F z)) := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a x =>
    rw [nativeActualLeftTensorLinear_tmul, nativeActualLeftTensorLinear_tmul, oldMark, newMark]
    have sandwich :
        (a ⊗ₜ[B] (e * x * e)) = ((1 : A) ⊗ₜ[B] e) * (a ⊗ₜ[B] x) * ((1 : A) ⊗ₜ[B] e) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
    simp only [sandwich, map_mul, read]

def nativeActualCornerTensorEquiv
    (split : ∀ x, p (i x) = x) (split' : ∀ y, p' (i' y) = y) :
    (A ⊗[B] M) ≃ₗ[A] M' :=
  nativeActualConjugateRetractEquiv F.toLinearEquiv (nativeActualLeftTensorLinear (A:=A) i)
    (nativeActualLeftTensorLinear (A:=A) p) i' p'
    (nativeActualLeftTensorLinear_retract i p split) split'
    (nativeActualCornerTensor_conjugate F i p i' p' e e' oldMark newMark read)

theorem nativeActualCornerTensorEquiv_tmul
    (split : ∀ x, p (i x) = x) (split' : ∀ y, p' (i' y) = y) (a : A) (x : M) :
    nativeActualCornerTensorEquiv F i p i' p' e e' oldMark newMark read split split' (a ⊗ₜ[B] x) =
      p' (F (a ⊗ₜ[B] i x)) := by
  change p' (F (nativeActualLeftTensorLinear (A:=A) i (a ⊗ₜ[B] x))) = _
  rw [nativeActualLeftTensorLinear_tmul]

#print axioms nativeActualCornerTensor_conjugate
#print axioms nativeActualCornerTensorEquiv
#print axioms nativeActualCornerTensorEquiv_tmul
end HigherReconstruction.D5ActualAffine
end
