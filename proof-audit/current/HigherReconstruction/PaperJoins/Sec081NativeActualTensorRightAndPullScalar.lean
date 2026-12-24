import HigherReconstruction.D5GeoCechAlg

/-! Extend the literal algebra equivalence through the actual tensor,
and pull the same central scalar action back along a ring equivalence.
These are actual maps, not a new abstract comparison. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open scoped TensorProduct
universe u
set_option autoImplicit false
set_option maxHeartbeats 500000
variable {R A B C : Type u} [CommRing R] [CommRing A] [Algebra R A]
  [Ring B] [Ring C] [Algebra R B] [Algebra R C]

def nativeActualTensorRightAlgEquiv81 (f : B≃ₐ[R]C) : A⊗[R]B≃ₐ[A]A⊗[R]C := by
  let g := base A f.toAlgHom
  let h := base A f.symm.toAlgHom
  have l (x : A⊗[R]B) : h (g x)=x := by
    induction x using TensorProduct.induction_on with
    | zero => rw [map_zero,map_zero]
    | tmul a b =>
      change base A f.symm.toAlgHom (base A f.toAlgHom (a⊗ₜ[R]b))=_
      rw [base_tmul,base_tmul]
      exact congrArg (fun y : B => a⊗ₜ[R]y) (f.symm_apply_apply b)
    | add x y hx hy => rw [map_add,map_add,hx,hy]
  have r (x : A⊗[R]C) : g (h x)=x := by
    induction x using TensorProduct.induction_on with
    | zero => rw [map_zero,map_zero]
    | tmul a d =>
      change base A f.toAlgHom (base A f.symm.toAlgHom (a⊗ₜ[R]d))=_
      rw [base_tmul,base_tmul]
      exact congrArg (fun y : C => a⊗ₜ[R]y) (f.apply_symm_apply d)
    | add x y hx hy => rw [map_add,map_add,hx,hy]
  exact AlgEquiv.ofBijective g ⟨Function.LeftInverse.injective l,fun y => ⟨h y,r y⟩⟩

theorem nativeActualTensorRightAlgEquiv_tmul81 (f : B≃ₐ[R]C) (a : A) (b : B) :
    nativeActualTensorRightAlgEquiv81 (A:=A) f (a⊗ₜ[R]b) = a⊗ₜ[R]f b :=
  base_tmul A f.toAlgHom a b

section
variable {S X Y : Type u} [CommRing S] [Ring X] [Ring Y] [Algebra S Y]
def nativeActualPullScalarAlongEndEquiv81 (f : X≃+*Y) : Algebra S X :=
  (f.symm.toRingHom.comp (algebraMap S Y)).toAlgebra' (by
    intro s x
    apply f.injective
    change f (f.symm (algebraMap S Y s)*x)= f (x*f.symm (algebraMap S Y s))
    rw [map_mul,map_mul,f.apply_symm_apply,Algebra.commutes])

def nativeActualScalarPullEndAlgEquiv81 (f : X≃+*Y) :
    letI := nativeActualPullScalarAlongEndEquiv81 (S:=S) f
    X≃ₐ[S]Y := by
  letI := nativeActualPullScalarAlongEndEquiv81 (S:=S) f
  exact {f with commutes' := fun s => f.apply_symm_apply (algebraMap S Y s)}

theorem nativeActualScalarPullEndAlgEquiv_read81 (f : X≃+*Y) (x : X) :
    nativeActualScalarPullEndAlgEquiv81 (S:=S) f x=f x := rfl
end
#print axioms nativeActualTensorRightAlgEquiv81
#print axioms nativeActualPullScalarAlongEndEquiv81
#print axioms nativeActualScalarPullEndAlgEquiv81
end HigherReconstruction.D5ActualAffine
end
