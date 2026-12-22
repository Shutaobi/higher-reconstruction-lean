import HigherReconstruction.HR67SameFOriginalStructureUnitGlue
import D5ActualRelativeStructureUnitCanonical
import D5ActualRelativeSectionUnitDirectImageHom

/-! The actual module-sheaf unit O_B → f_*O_X for the original f is an
ordinary isomorphism. The hom in the assembled isomorphism is exactly
the canonical unit used by the marked Čech augmentation, not merely a
map with the same source and target. No right derivation is asserted. -/

noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u

variable {X : Scheme.{u}} {R : CommRingCat.{u}}

theorem nativeSameFOriginalOrdinaryStructureUnit_isIso
    (f : X ⟶ Spec R) (topIso : IsIso f.appTop)
    (loc : NativeSameFOriginalFullPrincipalLocalization f) :
    IsIso (nativeActualRelativeStructureUnit f).toDirectImageHom := by
  let B := Spec R
  let O := nativeStructureModule B
  let P := nativeActualModuleDirectImage f (nativeStructureModule X)
  let u : O ⟶ P := (nativeActualRelativeStructureUnit f).toDirectImageHom
  have bij (V : B.Opensᵒᵖ) : Function.Bijective (u.val.app V).hom := by
    change Function.Bijective (f.app V.unop).hom
    exact nativeSameFOriginalStructureApp_bijective f topIso loc V.unop
  let eV (V : B.Opensᵒᵖ) : O.val.obj V ≅ P.val.obj V :=
    (LinearEquiv.ofBijective (u.val.app V).hom (bij V)).toModuleIso
  have heV (V : B.Opensᵒᵖ) : (eV V).hom = u.val.app V := by
    apply ModuleCat.hom_ext
    rfl
  let e : O.val ≅ P.val := PresheafOfModules.isoMk eV (by
    intro V W i
    rw [heV V, heV W]
    exact u.val.naturality i)
  have he : e.hom = u.val := PresheafOfModules.hom_ext (fun V => heV V)
  let h : O ≅ P :=
    { hom := u
      inv := ⟨e.inv⟩
      hom_inv_id := by
        apply SheafOfModules.hom_ext
        change u.val ≫ e.inv = 𝟙 O.val
        calc
          _ = e.hom ≫ e.inv := congrArg (fun w : O.val ⟶ P.val => w ≫ e.inv) he.symm
          _ = _ := e.hom_inv_id
      inv_hom_id := by
        apply SheafOfModules.hom_ext
        change e.inv ≫ u.val = 𝟙 P.val
        calc
          _ = e.inv ≫ e.hom := congrArg (fun w : O.val ⟶ P.val => e.inv ≫ w) he.symm
          _ = _ := e.inv_hom_id }
  exact (inferInstance : IsIso h.hom)

#print axioms nativeSameFOriginalOrdinaryStructureUnit_isIso
end HigherReconstruction.D5ActualAffine
end
