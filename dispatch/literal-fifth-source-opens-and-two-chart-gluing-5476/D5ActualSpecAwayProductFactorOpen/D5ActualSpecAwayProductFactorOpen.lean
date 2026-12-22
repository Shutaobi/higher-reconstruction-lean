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
variable [IsLocalization.Away a A] [IsLocalization.Away (a*b) S]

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
  let E : Spec (CommRingCat.of S) ≅ Spec (CommRingCat.of T) where
    hom := Spec.map (CommRingCat.ofHom e.toRingHom)
    inv := Spec.map (CommRingCat.ofHom e.symm.toRingHom)
    hom_inv_id := by
      have hh : e.toRingHom.comp e.symm.toRingHom = RingHom.id S := RingHom.ext e.apply_symm_apply
      simp only [← Spec.map_comp, ← CommRingCat.ofHom_comp, hh, CommRingCat.ofHom_id, Spec.map_id]
    inv_hom_id := by
      have hh : e.symm.toRingHom.comp e.toRingHom = RingHom.id T := RingHom.ext e.symm_apply_apply
      simp only [← Spec.map_comp, ← CommRingCat.ofHom_comp, hh, CommRingCat.ofHom_id, Spec.map_id]
  have hh : Spec.map (CommRingCat.ofHom f) = E.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap A T)) := by
    change _ = Spec.map (CommRingCat.ofHom e.toRingHom) ≫ Spec.map (CommRingCat.ofHom (algebraMap A T))
    simp only [← Spec.map_comp, ← CommRingCat.ofHom_comp, he]
  letI : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap A T))) :=
    IsOpenImmersion.of_isLocalization (S := T) (algebraMap R A b)
  rw [hh]
  infer_instance

#print axioms actualSpecAwayProductFactor_isOpen
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMPrincipalRingScheme
end
