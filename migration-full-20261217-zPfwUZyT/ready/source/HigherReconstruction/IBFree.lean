import HigherReconstruction.IBHom
import HigherReconstruction.HJClass

/-!
# Ordinary additive McKay decompositions give projective right endomorphism modules
-/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Central
open IsLocalRing
open scoped Classical
universe u
set_option maxRecDepth 4000
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 32000
variable {R : Type u} [CommRing R] {U X Y : Type u}
    [AddCommGroup U] [Module R U] [AddCommGroup X] [Module R X]
    [AddCommGroup Y] [Module R Y]
attribute [local instance] right_action
local notation "D" => (Module.End R U)ᵐᵒᵖ


open D5Contact.Formal.Geometry.Fibre.McKay

theorem free_hom [Module.Free R X] [Module.Finite R X]
    (i : R →ₗ[R] U) (p : U →ₗ[R] R) (e : ∀ r, p (i r) = r) :
    Module.Projective D (U →ₗ[R] X) := by
  let J := Module.Free.ChooseBasisIndex R X
  let a : X ≃ₗ[R] (J → R) := (Module.Free.chooseBasis R X).equivFun
  let f : X →ₗ[R] (J → U) :=
    LinearMap.pi fun j => i.comp ((LinearMap.proj j).comp a.toLinearMap)
  let g : (J → U) →ₗ[R] X :=
    a.symm.toLinearMap.comp (LinearMap.pi fun j => p.comp (LinearMap.proj j))
  haveI : Module.Projective D (U →ₗ[R] (J → U)) :=
    Module.Projective.of_equiv matrix.symm
  apply post_split f g
  intro x
  change a.symm (fun j => p (i (a x j))) = x
  simp only [e,a.symm_apply_apply]

variable {V : Type} {A : V → Type u} [∀ i, AddCommGroup (A i)] [∀ i, Module R (A i)]

theorem form_hom {l : List V} (d : Form R A X l)
    (j : R →ₗ[R] U) (q : U →ₗ[R] R) (e : ∀ r, q (j r) = r)
    (i : ∀ a, A a →ₗ[R] U) (p : ∀ a, U →ₗ[R] A a)
    (s : ∀ a x, p a (i a x) = x) : Module.Projective D (U →ₗ[R] X) := by
  induction d with
  | free X => exact free_hom j q e
  | term a =>
    haveI := post_id (U:=U) (R:=R)
    exact post_split (i a) (p a) (s a)
  | prod _ _ h g =>
    haveI := h
    haveI := g
    exact post_prod
  | via a _ h =>
    haveI := h
    exact post_split a.symm.toLinearMap a.toLinearMap a.apply_symm_apply

#print axioms free_hom
#print axioms form_hom

end HigherReconstruction.FiniteQuotient.Central

