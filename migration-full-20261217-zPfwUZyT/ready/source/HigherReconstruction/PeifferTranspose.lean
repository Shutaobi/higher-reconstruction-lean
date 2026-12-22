import HigherReconstruction.PeifferOrdNCCR
import Mathlib.LinearAlgebra.Dual.Defs

/-! # Reflexive dualization is an isomorphism of opposite endomorphism algebras
This is the variance step in the right-module use of IW. The field
structure is retained by the central scalar restriction. -/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.DualEnd
open Module MulOpposite
universe u
variable {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M]

theorem by_pairing (e : M ≃ₗ[R] Dual R M) (symm : ∀ x y, e x y = e y x) :
    IsReflexive R M where
  bijective_dual_eval' := by
    constructor
    · intro x y h
      apply e.injective
      apply LinearMap.ext
      intro z
      rw [symm x z,symm y z]
      exact LinearMap.congr_fun h (e z)
    · intro f
      let x := e.symm (f.comp e.toLinearMap)
      refine ⟨x,LinearMap.ext fun u => ?_⟩
      obtain ⟨z,rfl⟩ := e.surjective u
      change e z x = f (e z)
      rw [symm z x]
      exact LinearMap.congr_fun (e.apply_symm_apply _) z

variable (R M) [IsReflexive R M]

def dualize : (End R M)ᵐᵒᵖ →ₐ[R] End R (Dual R M) where
  toFun b := (unop b).dualMap
  map_add' a b := LinearMap.ext fun f => LinearMap.ext fun x => map_add f ((unop a) x) ((unop b) x)
  map_zero' := LinearMap.ext fun f => LinearMap.ext fun x => map_zero f
  map_mul' _ _ := rfl
  map_one' := rfl
  commutes' c := by
    apply LinearMap.ext
    intro f
    apply LinearMap.ext
    intro x
    exact map_smul f c x

def opposite : (End R M)ᵐᵒᵖ ≃ₐ[R] End R (Dual R M) := by
  apply AlgEquiv.ofBijective (dualize R M)
  constructor
  · intro a b h
    exact unop_injective ((dualMap_dualMap_eq_iff R M).mp
      (congrArg LinearMap.dualMap (show (unop a).dualMap = (unop b).dualMap from h)))
  · intro f
    let g := (evalEquiv R M).symm.toLinearMap.comp (f.dualMap.comp (Dual.eval R M))
    refine ⟨op g,LinearMap.ext fun u => LinearMap.ext fun x => ?_⟩
    change u ((evalEquiv R M).symm (f.dualMap (Dual.eval R M x))) = f u x
    rw [apply_evalEquiv_symm_apply]
    rfl

theorem opposite_apply (a : End R M) (f : Dual R M) (x : M) :
    opposite R M (op a) f x = f (a x) := rfl

#print axioms by_pairing
#print axioms opposite
end HigherReconstruction.FiniteQuotient.DualEnd
