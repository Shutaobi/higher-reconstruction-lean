import HigherReconstruction.HR67SameFFiniteStructureCechSheafProductDifferential
import HigherReconstruction.D5GeoCechRestrictions
import Mathlib.Algebra.Homology.ShortComplex.Basic

/-! The beginning of the actual augmented sheaf Čech resolution on the
original finite cover. The degree-zero product and its differential
are the checked sheaf objects, not a complex of independently chosen
modules of sections. The augmentation is the already fixed unit into
the original chart direct images. -/

noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open scoped BigOperators
universe u

variable (X : Scheme.{u}) [CompactSpace X]

theorem nativeSameFFiniteStructureCechSheafAugmentation_comp_zero :
    nativeSameFFiniteStructureCechSheafAugmentation X ≫
      nativeSameFFiniteStructureCechSheafDifferential X 0 = 0 := by
  apply Pi.hom_ext
  intro q
  change (nativeSameFFiniteStructureCechSheafAugmentation X ≫
      nativeSameFFiniteStructureCechSheafDifferential X 0) ≫
        nativeSameFFiniteStructureCechSheafProj X 1 q =
    (0 : nativeStructureModule X ⟶ nativeSameFFiniteStructureCechSheafCochains X 1) ≫
      nativeSameFFiniteStructureCechSheafProj X 1 q
  have faceUnit (i : Face q.val) :
      nativeSameFFiniteStructureCechSheafAugmentation X ≫
        (nativeSameFFiniteStructureCechSheafProj X 0 (face q i) ≫
          nativeSameFFiniteCechStructureSlotRestriction X (Finset.erase_subset i.val q.val)) =
        nativeSameFFiniteStructureCechSheafPairUnit X q := by
    rw [← Category.assoc, nativeSameFFiniteStructureCechSheafAugmentation_proj]
    exact nativeSameFFiniteStructureCechSheafFace_augment X q i
  rw [Category.assoc, nativeSameFFiniteStructureCechSheafDifferential_proj,
    Preadditive.comp_sum, Limits.zero_comp]
  simp_rw [Preadditive.comp_zsmul, faceUnit]
  rw [← Finset.sum_smul, twoSigns, zero_smul]

def nativeSameFFiniteStructureCechAugmentedShort : ShortComplex X.Modules :=
  ShortComplex.mk (nativeSameFFiniteStructureCechSheafAugmentation X)
    (nativeSameFFiniteStructureCechSheafDifferential X 0)
    (nativeSameFFiniteStructureCechSheafAugmentation_comp_zero X)

#print axioms nativeSameFFiniteStructureCechSheafAugmentation_comp_zero
#print axioms nativeSameFFiniteStructureCechAugmentedShort
end HigherReconstruction.D5ActualAffine
end
