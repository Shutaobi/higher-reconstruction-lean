import D5ActualStructureModuleRestrictionLocalized
import D5NativeKMPrincipalScalarsLocalization
import HigherReconstruction.D5NativeKMPrincipalOpen

/-! For the actual graph-coordinate inclusion, the structure sheaf as
module restricts to the true image open of the exact overlap embedding.
This is distinct from localization along a denominator of the base. -/
noncomputable section

namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.Spectra
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5ActualAffine
universe u
variable {K : Type u} [Field K]

theorem kmChart_structureModule_overlapRange_localized
    (c : K) (d : Side (Local.BaseRing c)) :
    letI : Algebra (nativeSpecTopSections (chartRing c d))
        ((Spec (chartRing c d)).presheaf.obj (op (overlapToChart c d).opensRange)) :=
      ((Spec (chartRing c d)).presheaf.map
        (homOfLE (show (overlapToChart c d).opensRange ≤ ⊤ from le_top)).op).hom.toAlgebra
    IsLocalizedModule (Submonoid.powers (nativeSpecSectionValue (chartRing c d) (coord d)))
      (show nativeSpecTopSections (chartRing c d) →ₗ[nativeSpecTopSections (chartRing c d)]
          (Spec (chartRing c d)).presheaf.obj (op (overlapToChart c d).opensRange) from
        nativeActualSectionsRestriction ⊤ (overlapToChart c d).opensRange le_top
          (nativeStructureModule (Spec (chartRing c d)))) := by
  rw [exact_principal_range c d]
  letI := nativeSpecBasicScalar (chartRing c d) (coord d)
  haveI : IsLocalization.Away (nativeSpecSectionValue (chartRing c d) (coord d))
      (nativeSpecBasicSections (chartRing c d) (coord d)) :=
    nativeSpecBasicSections_localizes (chartRing c d) (coord d)
  exact actualStructureModule_restriction_localized ⊤ _ le_top _

#print axioms kmChart_structureModule_overlapRange_localized

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.Spectra
end
