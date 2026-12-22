import D5ActualStructureModuleRestrictionLocalized
import D5NativeKMPrincipalScalarsLocalization

/-! The exact native coefficient map, with the two actual Spec section
rings pinned before applying the O-module theorem. The pointwise read
uses the actual module-sheaf restriction, not an algebraic proxy. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u

def nativeSpecStructureRestriction (A : CommRingCat.{u}) (a : A) :
    letI := nativeSpecBasicScalar A a
    nativeSpecTopSections A →ₗ[nativeSpecTopSections A] nativeSpecBasicSections A a :=
  letI := nativeSpecBasicScalar A a
  Algebra.linearMap (nativeSpecTopSections A) (nativeSpecBasicSections A a)

theorem nativeSpecStructureRestriction_readsActual (A : CommRingCat.{u}) (a : A)
    (x : nativeSpecTopSections A) :
    nativeSpecStructureRestriction A a x =
      (nativeStructureModule (Spec A)).val.map
        (homOfLE (show (PrimeSpectrum.basicOpen a : (Spec A).Opens) ≤ ⊤ from le_top)).op x := rfl

theorem nativeSpecStructureRestriction_localizes (A : CommRingCat.{u}) (a : A)
    (S : Submonoid (nativeSpecTopSections A)) :
    letI := nativeSpecBasicScalar A a
    ∀ [IsLocalization S (nativeSpecBasicSections A a)],
      IsLocalizedModule S (nativeSpecStructureRestriction A a) := by
  let W : (Spec A).Opens := PrimeSpectrum.basicOpen a
  letI := nativeSpecBasicScalar A a
  change ∀ [IsLocalization S (nativeSpecBasicSections A a)],
    IsLocalizedModule S (Algebra.linearMap (nativeSpecTopSections A) (nativeSpecBasicSections A a))
  intro hloc
  exact actualStructureModule_restriction_localized
    (X:=Spec A) (⊤ : (Spec A).Opens) W le_top S

end HigherReconstruction.D5ActualAffine

namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.Spectra
open HigherReconstruction.D5ActualAffine
universe u
variable {K : Type u} [Field K]

theorem kmChart_nativeStructureSections_basePrincipal_localized
    (c : K) (d : Side (Local.BaseRing c)) (s : Local.BaseRing c) :
    letI := nativeSpecBasicScalar (chartRing c d) ((chartCoeff c d) s)
    IsLocalizedModule (Submonoid.powers ((chartNativeScalar c d) s))
      (nativeSpecStructureRestriction (chartRing c d) ((chartCoeff c d) s)) := by
  letI := nativeSpecBasicScalar (chartRing c d) ((chartCoeff c d) s)
  haveI : IsLocalization.Away ((chartNativeScalar c d) s)
      (nativeSpecBasicSections (chartRing c d) ((chartCoeff c d) s)) :=
    kmChart_nativeBasePrincipal_localizes c d s
  exact nativeSpecStructureRestriction_localizes (chartRing c d) ((chartCoeff c d) s)
    (Submonoid.powers ((chartNativeScalar c d) s))

theorem kmOverlap_nativeStructureSections_basePrincipal_localized
    (c : K) (d : Side (Local.BaseRing c)) (s : Local.BaseRing c) :
    letI := nativeSpecBasicScalar (overlapRing c d) ((overlapCoeff c d) s)
    IsLocalizedModule (Submonoid.powers ((overlapNativeScalar c d) s))
      (nativeSpecStructureRestriction (overlapRing c d) ((overlapCoeff c d) s)) := by
  letI := nativeSpecBasicScalar (overlapRing c d) ((overlapCoeff c d) s)
  haveI : IsLocalization.Away ((overlapNativeScalar c d) s)
      (nativeSpecBasicSections (overlapRing c d) ((overlapCoeff c d) s)) :=
    kmOverlap_nativeBasePrincipal_localizes c d s
  exact nativeSpecStructureRestriction_localizes (overlapRing c d) ((overlapCoeff c d) s)
    (Submonoid.powers ((overlapNativeScalar c d) s))

#print axioms HigherReconstruction.D5ActualAffine.nativeSpecStructureRestriction_readsActual
#print axioms HigherReconstruction.D5ActualAffine.nativeSpecStructureRestriction_localizes
#print axioms kmChart_nativeStructureSections_basePrincipal_localized
#print axioms kmOverlap_nativeStructureSections_basePrincipal_localized

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.Spectra
end
