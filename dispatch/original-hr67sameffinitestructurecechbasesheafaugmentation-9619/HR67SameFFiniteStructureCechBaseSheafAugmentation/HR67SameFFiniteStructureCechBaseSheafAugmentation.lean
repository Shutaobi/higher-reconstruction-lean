import HigherReconstruction.HR67SameFActualModuleDirectImageFunctor
import HigherReconstruction.HR67SameFFiniteStructureCechSheafProductDifferential

/-! The actual Čech augmentation over the original base, before any
derived comparison. It is the canonical structure unit followed by
the actual f_* of the original product augmentation. Each projection,
on every open of the base, is the section map of the very composite
from the corresponding old singleton chart to that base. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
universe u
variable {X : Scheme.{u}} [CompactSpace X] {R : CommRingCat.{u}}

def nativeSameFFiniteStructureCechBaseSheafAugmentation (f : X ⟶ Spec R) :
    nativeStructureModule (Spec R) ⟶
      (nativeSameFActualModuleDirectImageFunctor f).obj
        (nativeSameFFiniteStructureCechSheafCochains X 0) :=
  (nativeActualRelativeStructureUnit f).toDirectImageHom ≫
    (nativeSameFActualModuleDirectImageFunctor f).map
      (nativeSameFFiniteStructureCechSheafAugmentation X)

theorem nativeSameFFiniteStructureCechBaseSheafAugmentation_proj (f : X ⟶ Spec R)
    (s : Intersection (nativeSameFFiniteAffineSize X) 0) :
    let F := nativeSameFActualModuleDirectImageFunctor f
    nativeSameFFiniteStructureCechBaseSheafAugmentation f ≫
        F.map (nativeSameFFiniteStructureCechSheafProj X 0 s) =
      (nativeActualRelativeStructureUnit f).toDirectImageHom ≫
        F.map (nativeSameFFiniteStructureCechSheafAugmentComponent X s) := by
  let F := nativeSameFActualModuleDirectImageFunctor f
  let u := (nativeActualRelativeStructureUnit f).toDirectImageHom
  let a := nativeSameFFiniteStructureCechSheafAugmentation X
  let p := nativeSameFFiniteStructureCechSheafProj X 0 s
  change (u ≫ F.map a) ≫ F.map p =
    u ≫ F.map (nativeSameFFiniteStructureCechSheafAugmentComponent X s)
  rw [Category.assoc, ← F.map_comp, nativeSameFFiniteStructureCechSheafAugmentation_proj]

theorem nativeSameFFiniteStructureCechBaseSheafAugmentation_proj_app (f : X ⟶ Spec R)
    (s : Intersection (nativeSameFFiniteAffineSize X) 0) (W : (Spec R).Opens) (b : chartRing W) :
    let F := nativeSameFActualModuleDirectImageFunctor f
    let U := nativeActualCechZeroOpen (nativeSameFFiniteAffineOpen X) s
    (((F.map (nativeSameFFiniteStructureCechSheafProj X 0 s)).val.app (op W)).hom)
      (((nativeSameFFiniteStructureCechBaseSheafAugmentation f).val.app (op W)).hom b) =
      ((U.ι ≫ f).app W).hom b := by
  let F := nativeSameFActualModuleDirectImageFunctor f
  exact congrArg
    (fun k : nativeStructureModule (Spec R) ⟶ F.obj
      (nativeSameFFiniteStructureCechSheafFamily X 0 s) => (k.val.app (op W)).hom b)
    (nativeSameFFiniteStructureCechBaseSheafAugmentation_proj f s)

#print axioms nativeSameFFiniteStructureCechBaseSheafAugmentation
#print axioms nativeSameFFiniteStructureCechBaseSheafAugmentation_proj
#print axioms nativeSameFFiniteStructureCechBaseSheafAugmentation_proj_app
end HigherReconstruction.D5ActualAffine
end
