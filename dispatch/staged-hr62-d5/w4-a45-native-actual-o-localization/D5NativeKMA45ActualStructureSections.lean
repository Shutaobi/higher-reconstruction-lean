import D5NativeKMA45PrincipalSections
import D5NativeKMPrincipalScalarsLocalization
import D5ActualStructureModuleRestrictionLocalized
import D5ActualStructureModuleUnitNormalization

/-!
Actual O-module restriction on the two authenticated A45 affine principal
opens. The ring homomorphisms are the same ones which give the A45
structure-sheaf section comparison, not an extra selected chart module.
No assertion on restriction of the original tilting bundle is made.
-/

noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.Spectra
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5ActualAffine
universe u
variable {K : Type u} [Field K]
variable (c : K) (i : {z : K // z ^ 2 = -1})

private abbrev A45O4 : CommRingCat.{u} := CommRingCat.of (FourthPivot c i)
private abbrev A45O5 : CommRingCat.{u} := CommRingCat.of (FifthPivot c i)
private abbrev A45OQ4 : A45O4 c i := fourthPivotQ c i
private abbrev A45OP5 : A45O5 c i := fifthPivotP c i
private abbrev A45W4 : (Spec (A45O4 c i)).Opens := PrimeSpectrum.basicOpen (A45OQ4 c i)
private abbrev A45W5 : (Spec (A45O5 c i)).Opens := PrimeSpectrum.basicOpen (A45OP5 c i)

theorem a45_nativeStructure4_localizes :
    letI := nativeSpecBasicScalar (A45O4 c i) (A45OQ4 c i)
    IsLocalizedModule (Submonoid.powers (nativeSpecSectionValue (A45O4 c i) (A45OQ4 c i)))
      (show nativeSpecTopSections (A45O4 c i) →ₗ[nativeSpecTopSections (A45O4 c i)]
          nativeSpecBasicSections (A45O4 c i) (A45OQ4 c i) from
        nativeActualSectionsRestriction ⊤ (A45W4 c i) le_top (nativeStructureModule (Spec (A45O4 c i)))) := by
  letI := nativeSpecBasicScalar (A45O4 c i) (A45OQ4 c i)
  haveI : IsLocalization.Away (nativeSpecSectionValue (A45O4 c i) (A45OQ4 c i))
      (nativeSpecBasicSections (A45O4 c i) (A45OQ4 c i)) :=
    nativeSpecBasicSections_localizes (A45O4 c i) (A45OQ4 c i)
  exact actualStructureModule_restriction_localized ⊤ (A45W4 c i) le_top _

theorem a45_nativeStructure5_localizes :
    letI := nativeSpecBasicScalar (A45O5 c i) (A45OP5 c i)
    IsLocalizedModule (Submonoid.powers (nativeSpecSectionValue (A45O5 c i) (A45OP5 c i)))
      (show nativeSpecTopSections (A45O5 c i) →ₗ[nativeSpecTopSections (A45O5 c i)]
          nativeSpecBasicSections (A45O5 c i) (A45OP5 c i) from
        nativeActualSectionsRestriction ⊤ (A45W5 c i) le_top (nativeStructureModule (Spec (A45O5 c i)))) := by
  letI := nativeSpecBasicScalar (A45O5 c i) (A45OP5 c i)
  haveI : IsLocalization.Away (nativeSpecSectionValue (A45O5 c i) (A45OP5 c i))
      (nativeSpecBasicSections (A45O5 c i) (A45OP5 c i)) :=
    nativeSpecBasicSections_localizes (A45O5 c i) (A45OP5 c i)
  exact actualStructureModule_restriction_localized ⊤ (A45W5 c i) le_top _

/-- Once the actual O multipliers agree under the A45 iso, the two actual
local endomorphisms act identically on corresponding overlap sections. -/
theorem a45_nativeStructureEnd_agrees_from_multiplier
    (f₄ : nativeStructureModule (Spec (A45O4 c i)) ⟶ nativeStructureModule (Spec (A45O4 c i)))
    (f₅ : nativeStructureModule (Spec (A45O5 c i)) ⟶ nativeStructureModule (Spec (A45O5 c i)))
    (h : (a45PrincipalSectionsIso c i).hom
        (evalLinear (A45W4 c i) (nativeStructureModule (Spec (A45O4 c i))) f₄ 1) =
          evalLinear (A45W5 c i) (nativeStructureModule (Spec (A45O5 c i))) f₅ 1)
    (a : nativeSpecBasicSections (A45O4 c i) (A45OQ4 c i)) :
    a45PullPrincipalLeft c i
        (evalLinear (A45W4 c i) (nativeStructureModule (Spec (A45O4 c i))) f₄ a) =
      a45PullPrincipalRight c i
        (evalLinear (A45W5 c i) (nativeStructureModule (Spec (A45O5 c i))) f₅
          ((a45PrincipalSectionsIso c i).hom a)) := by
  rw [nativeStructureModule_actualEnd_reads_multiplier (A45W4 c i) f₄ a,
    nativeStructureModule_actualEnd_reads_multiplier (A45W5 c i) f₅
      ((a45PrincipalSectionsIso c i).hom a)]
  let M := evalLinear (A45W4 c i) (nativeStructureModule (Spec (A45O4 c i))) f₄ 1
  have H (b : nativeSpecBasicSections (A45O4 c i) (A45OQ4 c i)) :
      a45PullPrincipalRight c i ((a45PrincipalSectionsIso c i).hom b) =
        a45PullPrincipalLeft c i b :=
    congrArg (fun F : nativeSpecBasicSections (A45O4 c i) (A45OQ4 c i) ⟶ _ => F b)
      (a45PrincipalSectionsIso_readBoth c i)
  rw [(a45PullPrincipalLeft c i).hom.map_mul, (a45PullPrincipalRight c i).hom.map_mul,
    H a, ← h, H M]

#print axioms a45_nativeStructure4_localizes
#print axioms a45_nativeStructure5_localizes
#print axioms a45_nativeStructureEnd_agrees_from_multiplier

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.Spectra
end
