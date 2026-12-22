import D5ActualRelativeStructureUnitCanonical
import D5ActualRelativeSectionUnitDirectImageHom
import D5ActualRelativeSectionUnitAlongComposite

/-! Restriction from the actual direct image of a structure sheaf to
the one for a literally factored scheme morphism. The only retag is
the equality of the actual composite with the given map to X. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X Y Z : Scheme.{u}} (g : Y ⟶ X) (h : Z ⟶ Y)
  (k : Z ⟶ X) (e : h ≫ g = k)

def nativeActualStructureDirectImageFactorMap :
    nativeActualModuleDirectImage g (nativeStructureModule Y) ⟶
      nativeActualModuleDirectImage k (nativeStructureModule Z) :=
  let η := NativeActualRelativeSectionUnit.fromDirectImageHom
    (𝟙 (nativeActualModuleDirectImage g (nativeStructureModule Y)))
  let ξ := η.alongComposite (nativeActualRelativeStructureUnit h)
  (show NativeActualRelativeSectionUnit k
      (nativeActualModuleDirectImage g (nativeStructureModule Y)) (nativeStructureModule Z) from
    e ▸ ξ).toDirectImageHom

theorem nativeActualStructureDirectImageFactorMap_read
    (W : X.Opens) (x : chartSections W (nativeActualModuleDirectImage g (nativeStructureModule Y))) :
    let p : k ⁻¹ᵁ W = (h ≫ g) ⁻¹ᵁ W :=
      congrArg (fun t : Z ⟶ X => t ⁻¹ᵁ W) e.symm
    ((nativeActualStructureDirectImageFactorMap g h k e).val.app (op W)).hom x =
      (Z.presheaf.map (eqToHom p).op).hom ((h.app (g ⁻¹ᵁ W)).hom x) := by
  subst k
  change (h.app (g ⁻¹ᵁ W)).hom x =
    (Z.presheaf.map (𝟙 (op ((h ≫ g) ⁻¹ᵁ W)))).hom ((h.app (g ⁻¹ᵁ W)).hom x)
  simp

theorem nativeActualStructureDirectImageFactorMap_augment :
    (nativeActualRelativeStructureUnit g).toDirectImageHom ≫
        nativeActualStructureDirectImageFactorMap g h k e =
      (nativeActualRelativeStructureUnit k).toDirectImageHom := by
  subst k
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro W
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (h.app (g ⁻¹ᵁ W.unop)).hom ((g.app W.unop).hom x) =
    ((h ≫ g).app W.unop).hom x
  rfl

#print axioms nativeActualStructureDirectImageFactorMap
#print axioms nativeActualStructureDirectImageFactorMap_read
#print axioms nativeActualStructureDirectImageFactorMap_augment
end HigherReconstruction.D5ActualAffine
end
