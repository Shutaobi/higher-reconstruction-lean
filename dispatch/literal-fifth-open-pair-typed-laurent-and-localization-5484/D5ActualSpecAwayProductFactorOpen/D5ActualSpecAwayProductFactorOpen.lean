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
  letI : Algebra R T := ((algebraMap A T).comp (algebraMap R A)).toAlgebra
  letI : IsScalarTower R A T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : IsLocalization.Away (a*b) T := IsLocalization.Away.mul' A T a b
  let e : T ≃ₐ[R] S := IsLocalization.algEquiv (Submonoid.powers (a*b)) T S
  have he : e.toRingHom.comp (algebraMap A T) = f := by
    apply IsLocalization.ringHom_ext (Submonoid.powers a)
    apply RingHom.ext
    intro t
    change e (algebraMap A T (algebraMap R A t)) = f (algebraMap R A t)
    exact (e.commutes t).trans (DFunLike.congr_fun hf t).symm
  have hh : exactSpecMap f = (exactSpecRingEquiv e.toRingEquiv).hom ≫
      exactSpecMap (algebraMap A T) := by
    simpa only [exactSpecMap, exactSpecRingEquiv, ← Spec.map_comp, ← CommRingCat.ofHom_comp] using
      congrArg (fun p : A →+* S => Spec.map (CommRingCat.ofHom p)) he.symm
  letI : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap A T))) :=
    IsOpenImmersion.of_isLocalization (S := T) (algebraMap R A b)
  change IsOpenImmersion (exactSpecMap f)
  rw [hh]
  infer_instance

#print axioms actualSpecAwayProductFactor_isOpen
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMPrincipalRingScheme
end
