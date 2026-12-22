import D5ActualMeetTopModuleBack
import D5ActualOriginalCechCoefficientAugmentationLeg

/-! Actual top-meet identification for the same T. Its forward arrow
is the original augmentation leg, not a replacement of T. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X : Scheme.{u}}

def nativeActualMeetTopModuleIso (T : X.Modules) :
    T ≅ nativeActualMeetCoefficientSheaf (⊤ : X.Opens) T where
  hom := nativeActualMeetCoefficientAugmentationLeg (⊤ : X.Opens) T
  inv := nativeActualMeetTopBack T
  hom_inv_id := by
    apply SheafOfModules.hom_ext
    apply PresheafOfModules.hom_ext
    intro V
    apply ConcreteCategory.hom_ext
    intro x
    exact (nativeActualMeetSectionsInsideEquiv (⊤ : X.Opens) V.unop le_top T).symm_apply_apply x
  inv_hom_id := by
    apply SheafOfModules.hom_ext
    apply PresheafOfModules.hom_ext
    intro V
    apply ConcreteCategory.hom_ext
    intro x
    exact (nativeActualMeetSectionsInsideEquiv (⊤ : X.Opens) V.unop le_top T).apply_symm_apply x

theorem nativeActualMeetTopModuleIso_hom_sections (T : X.Modules) (V : X.Opens)
    (x : chartSections V T) :
    (nativeActualMeetTopModuleIso T).hom.val.app (op V) x =
      nativeActualMeetSectionsInsideEquiv (⊤ : X.Opens) V le_top T x := rfl

theorem nativeActualMeetTopModuleIso_inv_sections (T : X.Modules) (V : X.Opens)
    (x : chartSections V (nativeActualMeetCoefficientSheaf (⊤ : X.Opens) T)) :
    (nativeActualMeetTopModuleIso T).inv.val.app (op V) x =
      (nativeActualMeetSectionsInsideEquiv (⊤ : X.Opens) V le_top T).symm x := rfl

#print axioms nativeActualMeetTopModuleIso
#print axioms nativeActualMeetTopModuleIso_hom_sections
#print axioms nativeActualMeetTopModuleIso_inv_sections
end HigherReconstruction.D5ActualAffine
end
