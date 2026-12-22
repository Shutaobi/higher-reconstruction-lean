import D5ActualKMSpinPlusMixedULineSecondLocalization
import D5ActualKMSpinPlusMixedV2LineAwayEquiv
import HROriginalKMPrincipalRingScheme
import D5GeoKMUniversalSixthActualFivePivotIntersections

/-! Both original line overlap arrows are open immersions, using the
specific checked principal ring diagrams for the genuine same mixed
line. This only transports a literal Spec map along its ring isomorphism. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMPrincipalRingScheme
universe u

private theorem actualKMSpinMixedLineOpen_of_principal_equiv
    {A B : Type u} [CommRing A] [CommRing B] (d : A)
    (e : Localization.Away d ≃+* B) (f : A →+* B)
    (h : e.toRingHom.comp (algebraMap A (Localization.Away d)) = f) :
    IsOpenImmersion (exactSpecMap f) := by
  have hh : exactSpecMap f = (exactSpecRingEquiv e).hom ≫
      exactSpecMap (algebraMap A (Localization.Away d)) := by
    simpa only [exactSpecMap,exactSpecRingEquiv,← Spec.map_comp,← CommRingCat.ofHom_comp] using
      congrArg (fun p : A →+* B => Spec.map (CommRingCat.ofHom p)) h.symm
  letI : IsOpenImmersion (exactSpecMap (algebraMap A (Localization.Away d))) :=
    exactPrincipalSpec_open d
  letI : IsOpenImmersion (exactSpecRingEquiv e).hom := IsOpenImmersion.of_isIso _
  rw [hh]
  exact IsOpenImmersion.comp (exactSpecRingEquiv e).hom (exactSpecMap (algebraMap A (Localization.Away d)))

variable (K : Type u) [Field K]

theorem actualKMSpinPlusMixedLine_UOpen :
    IsOpenImmersion (exactSpecMap (actualKMSpinPlusWallUOpenToMixed K)) :=
  actualKMSpinMixedLineOpen_of_principal_equiv (actualKMSpinPlusMixedULineCoordinate K)
    (actualKMSpinPlusMixedULineAwayAlgEquiv K).toRingEquiv (actualKMSpinPlusWallUOpenToMixed K)
    (RingHom.ext (actualKMSpinPlusMixedULineAwayAlgEquiv_reads K))

variable [CharZero K]

theorem actualKMSpinPlusMixedLine_V2Open :
    IsOpenImmersion (exactSpecMap (actualKMSpinPlusWallVLineToMixed K)) :=
  actualKMSpinMixedLineOpen_of_principal_equiv (actualKMSpinPlusMixedV2LineDenom K)
    (actualKMSpinPlusMixedV2LineAwayEquiv K) (actualKMSpinPlusWallVLineToMixed K)
    (RingHom.ext (actualKMSpinPlusMixedV2LineAwayEquiv_reads K))

#print axioms actualKMSpinPlusMixedLine_UOpen
#print axioms actualKMSpinPlusMixedLine_V2Open
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
