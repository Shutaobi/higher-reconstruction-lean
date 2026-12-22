import D5ActualSectionsRestrictionOver
import D5ActualLocalizedModuleRestrictBase

/-! The actual section face, localizing at the image of the original
denominator, localizes over the original source affine chart too. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X : Scheme.{u}}

theorem nativeActualSectionsRestrictionOver_localized
    (U V W : X.Opens) (hVU : V ≤ U) (hWV : W ≤ V) (T : X.Modules)
    (S : Submonoid (X.presheaf.obj (op U)))
    (loc :
      letI : Algebra (X.presheaf.obj (op U)) (X.presheaf.obj (op V)) := (nativeActualOpenRingRestriction U V hVU).toAlgebra
      letI : Module (X.presheaf.obj (op V)) (chartSections W T) := nativeActualSectionModule V W hWV T
      IsLocalizedModule (Algebra.algebraMapSubmonoid (X.presheaf.obj (op V)) S)
        (show chartSections V T →ₗ[X.presheaf.obj (op V)] chartSections W T from
          nativeActualSectionsRestriction V W hWV T)) :
    letI : Module (X.presheaf.obj (op U)) (chartSections V T) := nativeActualSectionModule U V hVU T
    letI : Module (X.presheaf.obj (op U)) (chartSections W T) := nativeActualSectionModule U W (hWV.trans hVU) T
    IsLocalizedModule S (nativeActualSectionsRestrictionOver U V W hVU hWV T) := by
  let R : CommRingCat.{u} := X.presheaf.obj (op U)
  let D : CommRingCat.{u} := X.presheaf.obj (op V)
  letI : Algebra R D := (nativeActualOpenRingRestriction U V hVU).toAlgebra
  letI : Module D (chartSections W T) := nativeActualSectionModule V W hWV T
  letI : Module R (chartSections V T) := nativeActualSectionModule U V hVU T
  letI : Module R (chartSections W T) := nativeActualSectionModule U W (hWV.trans hVU) T
  letI : IsScalarTower R D (chartSections V T) := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  letI : IsScalarTower R D (chartSections W T) := nativeActualSectionModule_over_tower U V W hVU hWV T
  let res : chartSections V T →ₗ[D] chartSections W T :=
    nativeActualSectionsRestriction V W hWV T
  exact actualLocalizedModule_restrictBase S res loc

#print axioms nativeActualSectionsRestrictionOver_localized
end HigherReconstruction.D5ActualAffine
end
