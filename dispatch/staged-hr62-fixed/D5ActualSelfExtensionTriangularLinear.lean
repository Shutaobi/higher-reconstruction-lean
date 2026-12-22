import Mathlib.LinearAlgebra.Prod
import Mathlib.Tactic.Abel

/-! Literal two-factor unipotent transitions for a self-extension.
The first factor is the subobject, the second the quotient. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
universe u v
variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M]

def nativeActualSelfExtensionTransition (f : Module.End R M) : (M × M) ≃ₗ[R] (M × M) where
  toFun p := (p.1 + f p.2, p.2)
  invFun p := (p.1 - f p.2, p.2)
  left_inv := by
    intro p
    exact Prod.ext (add_sub_cancel_right p.1 (f p.2)) rfl
  right_inv := by
    intro p
    exact Prod.ext (sub_add_cancel p.1 (f p.2)) rfl
  map_add' := by
    intro p q
    apply Prod.ext _ rfl
    change (p.1 + q.1) + f (p.2 + q.2) = (p.1 + f p.2) + (q.1 + f q.2)
    rw [map_add]
    abel
  map_smul' := by
    intro a p
    apply Prod.ext _ rfl
    change a • p.1 + f (a • p.2) = a • (p.1 + f p.2)
    rw [map_smul, smul_add]

theorem nativeActualSelfExtensionTransition_apply
    (f : Module.End R M) (p : M × M) :
    nativeActualSelfExtensionTransition f p = (p.1 + f p.2, p.2) := rfl

theorem nativeActualSelfExtensionTransition_trans
    (f g : Module.End R M) :
    (nativeActualSelfExtensionTransition f).trans (nativeActualSelfExtensionTransition g) =
      nativeActualSelfExtensionTransition (f + g) := by
  apply LinearEquiv.ext
  intro p
  apply Prod.ext _ rfl
  change (p.1 + f p.2) + g p.2 = p.1 + (f p.2 + g p.2)
  exact add_assoc _ _ _

theorem nativeActualSelfExtensionTransition_zero :
    nativeActualSelfExtensionTransition (0 : Module.End R M) = LinearEquiv.refl R (M × M) := by
  apply LinearEquiv.ext
  intro p
  exact Prod.ext (by change p.1 + (0 : Module.End R M) p.2 = p.1; simp) rfl

theorem nativeActualSelfExtensionTransition_symm
    (f : Module.End R M) :
    (nativeActualSelfExtensionTransition f).symm = nativeActualSelfExtensionTransition (-f) := by
  apply LinearEquiv.ext
  intro p
  apply Prod.ext _ rfl
  change p.1 - f p.2 = p.1 + (-f) p.2
  rw [sub_eq_add_neg, LinearMap.neg_apply]

#print axioms nativeActualSelfExtensionTransition_trans
#print axioms nativeActualSelfExtensionTransition_zero
#print axioms nativeActualSelfExtensionTransition_symm
end HigherReconstruction.D5ActualAffine
end
