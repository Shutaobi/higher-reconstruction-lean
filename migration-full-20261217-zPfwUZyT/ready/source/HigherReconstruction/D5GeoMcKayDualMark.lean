import HigherReconstruction.D5GeoCechTensorSpecialization
import Mathlib.LinearAlgebra.Dual.Defs

/-! Switch End^op to the endomorphisms of the dual, retaining the center and
literally the projectors of the duals of the same marked summands. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Cech.Time
open MulOpposite Module
universe u
variable {S X A : Type u} [CommRing S] [AddCommGroup X] [Module S X]
  [AddCommGroup A] [Module S A]

def dualEndHom : (Module.End S X)ᵐᵒᵖ →ₐ[S] Module.End S (Module.Dual S X) where
  toFun f := f.unop.dualMap
  map_zero' := by
    ext p x
    exact map_zero p
  map_one' := rfl
  map_add' f g := by
    ext p x
    exact map_add p (f.unop x) (g.unop x)
  map_mul' f g := rfl
  commutes' r := by
    ext p x
    change p (r • x) = r • p x
    exact map_smul p r x

theorem dualEndHom_bijective [IsReflexive S X] :
    Function.Bijective (dualEndHom (S:=S) (X:=X)) := by
  constructor
  · intro a b h
    apply MulOpposite.unop_injective
    exact (Module.dualMap_dualMap_eq_iff S X).mp (congrArg LinearMap.dualMap h)
  · intro g
    let e := evalEquiv S X
    let f : Module.End S X := e.symm.toLinearMap.comp (g.dualMap.comp e.toLinearMap)
    refine ⟨op f,?_⟩
    ext p x
    change p (f x) = g p x
    exact apply_evalEquiv_symm_apply S X p (g.dualMap (e x))

def dualEnd [IsReflexive S X] :
    (Module.End S X)ᵐᵒᵖ ≃ₐ[S] Module.End S (Module.Dual S X) :=
  AlgEquiv.ofBijective dualEndHom dualEndHom_bijective

theorem dualEnd_projector [IsReflexive S X]
    (j : A →ₗ[S] X) (p : X →ₗ[S] A) :
    dualEnd (op (j.comp p)) = p.dualMap.comp j.dualMap := rfl

theorem dual_split (j : A →ₗ[S] X) (p : X →ₗ[S] A)
    (h : p.comp j = LinearMap.id) :
    j.dualMap.comp p.dualMap = LinearMap.id := by
  exact congrArg LinearMap.dualMap h

def dualUnit : Module.Dual S S ≃ₗ[S] S where
  toFun f := f 1
  invFun x := LinearMap.lsmul S S x
  left_inv f := by
    apply LinearMap.ext
    intro x
    change f 1 * x = f x
    rw [mul_comm]
    calc
      x * f 1 = x • f 1 := rfl
      _ = f (x • (1:S)) := (map_smul f x 1).symm
      _ = f x := by rw [smul_eq_mul,mul_one]
  right_inv x := mul_one x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem dualEnd_free [IsReflexive S X]
    (j : S →ₗ[S] X) (p : X →ₗ[S] S) :
    dualEnd (op (j.comp p)) =
      (p.dualMap.comp (dualUnit (S:=S)).symm.toLinearMap).comp
        ((dualUnit (S:=S)).toLinearMap.comp j.dualMap) := by
  ext l x
  rw [dualEnd_projector]
  change p.dualMap (j.dualMap l) x =
    p.dualMap ((dualUnit (S:=S)).symm ((dualUnit (S:=S)) (j.dualMap l))) x
  rw [LinearEquiv.symm_apply_apply]

theorem dualEnd_sandwich [IsReflexive S X] (a x b : Module.End S X) :
    dualEnd (op (a*x*b)) = dualEnd (op b) * dualEnd (op x) * dualEnd (op a) := by
  calc
    dualEnd (op (a*x*b)) = dualEnd (op b * op x * op a) := rfl
    _ = _ := by rw [map_mul, map_mul]

theorem center_from_free (j : S →ₗ[S] X) (p : X →ₗ[S] S)
    (split : p.comp j = LinearMap.id) (z : Module.End S X)
    (central : ∀ w : Module.End S X, z*w=w*z) :
    z = algebraMap S (Module.End S X) (p (z (j 1))) := by
  apply LinearMap.ext
  intro x
  let w : Module.End S X := (LinearMap.lsmul S X).flip x ∘ₗ p
  have he := DFunLike.congr_fun (central w) (j 1)
  change z (p (j 1) • x) = p (z (j 1)) • x at he
  have h₁ := DFunLike.congr_fun split (1 : S)
  change p (j 1) = 1 at h₁
  rw [h₁,one_smul] at he
  exact he

def centreEquiv_from_free {Γ : Type u} [Ring Γ] [Algebra S Γ]
    (f : Γ ≃+* Module.End S X) (j : S →ₗ[S] X) (p : X →ₗ[S] S)
    (split : p.comp j = LinearMap.id)
    (reading : ∀ r, p (f (algebraMap S Γ r) (j 1)) = r) : Γ ≃ₐ[S] Module.End S X where
  toRingEquiv := f
  commutes' r := by
    change f (algebraMap S Γ r) = algebraMap S (Module.End S X) r
    rw [center_from_free j p split (f (algebraMap S Γ r)) (fun w => ?_), reading]
    obtain ⟨w,rfl⟩ := f.surjective w
    rw [←map_mul,←map_mul,Algebra.commutes]

#print axioms centreEquiv_from_free

#print axioms center_from_free

#print axioms dualEnd_sandwich

#print axioms dualEnd
#print axioms dualEnd_projector
#print axioms dualEnd_free
end HigherReconstruction.D5Contact.Formal.Geometry.Cech.Time
