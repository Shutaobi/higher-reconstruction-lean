import HigherReconstruction.PeifferCornerEval

/-! # The e-part of a finitely generated projective belongs to add(G)
We first identify the e-part of a finite free Λ-module, then apply
the actual section and retraction of a finite free cover.
-/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Corner
open MulOpposite
universe u v
variable {T G : Type u} [CommRing T] [AddCommGroup G] [Module T G]
    (C : Corner T G)

variable {X Y Z : Type u} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
  [Module T X] [Module T Y] [Module T Z]
  [Module (Module.End T G)ᵐᵒᵖ X] [Module (Module.End T G)ᵐᵒᵖ Y]
  [Module (Module.End T G)ᵐᵒᵖ Z]
  [IsScalarTower T (Module.End T G)ᵐᵒᵖ X] [IsScalarTower T (Module.End T G)ᵐᵒᵖ Y]
  [IsScalarTower T (Module.End T G)ᵐᵒᵖ Z]


def coord (n : ℕ) (j : Fin n) :
    C.cutE (Fin n → (Module.End T G)ᵐᵒᵖ) →ₗ[T] C.cutE (Module.End T G)ᵐᵒᵖ where
  toFun f := ⟨f.val j, congrFun ((C.cut_mem _).mp f.property) j⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def freeCut (n : ℕ) :
    C.cutE (Fin n → (Module.End T G)ᵐᵒᵖ) ≃ₗ[T] (Fin n → G) where
  toFun f j := C.evalRegular (C.coord n j f)
  invFun w := ⟨fun j => (C.evalRegular.symm (w j)).val, funext
    (fun j => (C.cut_mem _).mp (C.evalRegular.symm (w j)).property)⟩
  left_inv f := Subtype.ext (funext fun j =>
    congrArg Subtype.val (C.evalRegular.symm_apply_apply (C.coord n j f)))
  right_inv w := funext (fun j => C.evalRegular.apply_symm_apply (w j))
  map_add' f g := funext fun j =>
    map_add (C.evalRegular.toLinearMap.comp (C.coord n j)) f g
  map_smul' c f := funext fun j =>
    map_smul (C.evalRegular.toLinearMap.comp (C.coord n j)) c f

theorem proj_retract [Module.Finite T X] [Module.Projective (Module.End T G)ᵐᵒᵖ X] :
    ∃ (n : ℕ) (i : C.cutE X →ₗ[T] (Fin n → G)) (p : (Fin n → G) →ₗ[T] C.cutE X),
      p.comp i = LinearMap.id := by
  letI := Module.Finite.of_restrictScalars_finite T (Module.End T G)ᵐᵒᵖ X
  obtain ⟨n,f,g,_,_,e⟩ := Module.Finite.exists_comp_eq_id_of_projective (Module.End T G)ᵐᵒᵖ X
  refine ⟨n,(C.freeCut n).toLinearMap.comp (C.cutMap g),
    (C.cutMap f).comp (C.freeCut n).symm.toLinearMap,LinearMap.ext ?_⟩
  intro x
  change C.cutMap f ((C.freeCut n).symm (C.freeCut n (C.cutMap g x))) = x
  rw [LinearEquiv.symm_apply_apply]
  exact Subtype.ext (LinearMap.congr_fun e x.val)

#print axioms proj_retract
end HigherReconstruction.FiniteQuotient.Corner

