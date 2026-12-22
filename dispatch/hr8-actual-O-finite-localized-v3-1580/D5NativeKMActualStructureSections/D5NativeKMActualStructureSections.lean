import D5ActualStructureModuleRestrictionLocalized
import D5NativeKMPrincipalScalarsLocalization

/-! On the exact first KM charts and overlap, the true structure-sheaf
module restricts along the same original base s. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.Spectra
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5ActualAffine
universe u
variable {K : Type u} [Field K]

theorem kmChart_nativeStructureSections_basePrincipal_localized
    (c : K) (d : Side (Local.BaseRing c)) (s : Local.BaseRing c) :
    letI := nativeActualSectionModule ⊤ (PrimeSpectrum.basicOpen ((chartCoeff c d) s)) le_top
      (nativeStructureModule (Spec (chartRing c d)))
    IsLocalizedModule (Submonoid.powers ((chartNativeScalar c d) s))
      (nativeActualSectionsRestriction ⊤ (PrimeSpectrum.basicOpen ((chartCoeff c d) s)) le_top
        (nativeStructureModule (Spec (chartRing c d)))) := by
  letI := nativeSpecBasicScalar (chartRing c d) ((chartCoeff c d) s)
  haveI : IsLocalization.Away ((chartNativeScalar c d) s)
      (nativeSpecBasicSections (chartRing c d) ((chartCoeff c d) s)) :=
    kmChart_nativeBasePrincipal_localizes c d s
  exact actualStructureModule_restriction_localized ⊤ _ le_top _

theorem kmOverlap_nativeStructureSections_basePrincipal_localized
    (c : K) (d : Side (Local.BaseRing c)) (s : Local.BaseRing c) :
    letI := nativeActualSectionModule ⊤ (PrimeSpectrum.basicOpen ((overlapCoeff c d) s)) le_top
      (nativeStructureModule (Spec (overlapRing c d)))
    IsLocalizedModule (Submonoid.powers ((overlapNativeScalar c d) s))
      (nativeActualSectionsRestriction ⊤ (PrimeSpectrum.basicOpen ((overlapCoeff c d) s)) le_top
        (nativeStructureModule (Spec (overlapRing c d)))) := by
  letI := nativeSpecBasicScalar (overlapRing c d) ((overlapCoeff c d) s)
  haveI : IsLocalization.Away ((overlapNativeScalar c d) s)
      (nativeSpecBasicSections (overlapRing c d) ((overlapCoeff c d) s)) :=
    kmOverlap_nativeBasePrincipal_localizes c d s
  exact actualStructureModule_restriction_localized ⊤ _ le_top _

#print axioms kmChart_nativeStructureSections_basePrincipal_localized
#print axioms kmOverlap_nativeStructureSections_basePrincipal_localized

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.Spectra
end
