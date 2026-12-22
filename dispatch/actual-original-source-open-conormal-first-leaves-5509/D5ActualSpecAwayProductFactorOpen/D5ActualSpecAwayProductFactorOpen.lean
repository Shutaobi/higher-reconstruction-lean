import HROriginalKMPrincipalRingScheme
import D5GeoKMUniversalSixthActualFivePivotIntersections

/-! An exact algebra map from the a-localization to the a·b
localization is an open immersion of spectra. No arbitrary Scheme
pullback is needed: realize it as the actual second localization
and compare the literal ring maps. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMPrincipalRingScheme
universe u
variable {R A S : Type u} [CommRing R] [CommRing A] [CommRing S]
variable [Algebra R A] [Algebra R S] (a b : R)
variable [locA : IsLocalization.Away a A] [locS : IsLocalization.Away (a*b) S]

include locA locS in
theorem actualSpecAwayProductFactor_isOpen (f : A →+* S)
    (hf : f.comp (algebraMap R A) = algebraMap R S) :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom f)) := by
  let T := Localization.Away (algebraMap R A b)
  -- Use the native localization algebra and its native scalar tower.
  letI : IsLocalization.Away (a*b) T := IsLocalization.Away.mul' A T a b
  let e : T ≃ₐ[R] S := IsLocalization.algEquiv (Submonoid.powers (a*b)) T S
  have he : e.toRingHom.comp (algebraMap A T) = f := by
    apply IsLocalization.ringHom_ext (Submonoid.powers a)
    apply RingHom.ext
    intro t
    change e (algebraMap A T (algebraMap R A t)) = f (algebraMap R A t)
    rw [← IsScalarTower.algebraMap_apply R A T]
    exact (e.commutes t).trans (DFunLike.congr_fun hf t).symm
  have hh : exactSpecMap f = (exactSpecRingEquiv e.toRingEquiv).hom ≫
      exactSpecMap (algebraMap A T) := by
    simpa only [exactSpecMap, exactSpecRingEquiv, ← Spec.map_comp, ← CommRingCat.ofHom_comp] using
      congrArg (fun p : A →+* S => Spec.map (CommRingCat.ofHom p)) he.symm
  letI : IsOpenImmersion (exactSpecMap (algebraMap A T)) :=
    exactPrincipalSpec_open (algebraMap R A b)
  letI : IsOpenImmersion (exactSpecRingEquiv e.toRingEquiv).hom := IsOpenImmersion.of_isIso _
  change IsOpenImmersion (exactSpecMap f)
  rw [hh]
  exact IsOpenImmersion.comp (exactSpecRingEquiv e.toRingEquiv).hom (exactSpecMap (algebraMap A T))

#print axioms actualSpecAwayProductFactor_isOpen
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMPrincipalRingScheme
end
