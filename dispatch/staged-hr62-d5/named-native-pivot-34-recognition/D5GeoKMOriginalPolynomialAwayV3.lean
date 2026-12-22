import D5GeoKMOriginalMvPolynomialPushoutUniverses
import D5GeoKMOriginalPrincipalPairEpi
import D5GeoKMOriginalPushoutDiagramIso

/-! Inverting one named first coefficient in the polynomial ambient
agrees with polynomial extension of its coefficient localization.
No other slot or coefficient is inverted here. The index type is small
(the actual ambient uses Fin 4); coefficients retain arbitrary universe. -/
noncomputable section
namespace HigherReconstruction.D5Contact.HROriginalPolynomialAway
open CategoryTheory CategoryTheory.Limits
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.NamedPrincipalBaseChange
open HigherReconstruction.D5Contact.HROriginalMvPolynomialPushoutUniverses
open HigherReconstruction.D5Contact.HROriginalPrincipalPairEpi
open HigherReconstruction.D5Contact.HROriginalPushoutDiagramIso
universe u
variable (J : Type) (R : Type u) [CommRing R] (x : R)

abbrev polynomialAmbientCoeff : R →+* MvPolynomial J R := MvPolynomial.C

abbrev polynomialAwayAmbient := Localization.Away (polynomialAmbientCoeff J R x)
abbrev polynomialOfAway := MvPolynomial J (Localization.Away x)

private theorem polynomialAwayCoeff_isPushout :
    IsPushout (CommRingCat.ofHom (RingHom.id R)) (CommRingCat.ofHom (algebraMap R (Localization.Away x)))
      (CommRingCat.ofHom (algebraMap R (Localization.Away x))) (𝟙 _) :=
  pushoutOfEpiFactor (𝟙 _) (CommRingCat.ofHom (algebraMap R (Localization.Away x))) _ (Category.id_comp _)

theorem polynomialOfAway_isPushout :
    IsPushout (CommRingCat.ofHom (polynomialAmbientCoeff J R)) (CommRingCat.ofHom (algebraMap R (Localization.Away x)))
      (CommRingCat.ofHom (MvPolynomial.map (algebraMap R (Localization.Away x)) : MvPolynomial J R →+* polynomialOfAway J R x))
      (CommRingCat.ofHom (MvPolynomial.C : Localization.Away x →+* polynomialOfAway J R x)) :=
  originalPolynomialPushout J (polynomialAwayCoeff_isPushout R x)

def polynomialAwayIso : CommRingCat.of (polynomialAwayAmbient J R x) ≅ CommRingCat.of (polynomialOfAway J R x) :=
  originalPushoutDiagramIso (principalLocalization_isPushout (polynomialAmbientCoeff J R) x).flip
    (polynomialOfAway_isPushout J R x) (Iso.refl _) (Iso.refl _) (Iso.refl _)
    ((Category.comp_id _).trans (Category.id_comp _).symm) ((Category.comp_id _).trans (Category.id_comp _).symm)

theorem polynomialAwayIso_readsAmbient :
    CommRingCat.ofHom (algebraMap (MvPolynomial J R) (polynomialAwayAmbient J R x)) ≫
        (polynomialAwayIso J R x).hom =
      CommRingCat.ofHom (MvPolynomial.map (algebraMap R (Localization.Away x))) :=
  (originalPushoutDiagramIso_left (principalLocalization_isPushout (polynomialAmbientCoeff J R) x).flip
    (polynomialOfAway_isPushout J R x) (Iso.refl _) (Iso.refl _) (Iso.refl _)
    ((Category.comp_id _).trans (Category.id_comp _).symm) ((Category.comp_id _).trans (Category.id_comp _).symm)).trans
      (Category.id_comp _)

theorem polynomialAwayIso_readsCoeff :
    CommRingCat.ofHom (localizeAlong (polynomialAmbientCoeff J R) x) ≫ (polynomialAwayIso J R x).hom =
      CommRingCat.ofHom (MvPolynomial.C : Localization.Away x →+* polynomialOfAway J R x) :=
  (originalPushoutDiagramIso_right (principalLocalization_isPushout (polynomialAmbientCoeff J R) x).flip
    (polynomialOfAway_isPushout J R x) (Iso.refl _) (Iso.refl _) (Iso.refl _)
    ((Category.comp_id _).trans (Category.id_comp _).symm) ((Category.comp_id _).trans (Category.id_comp _).symm)).trans
      (Category.id_comp _)

theorem polynomialAwayIso_slot (j : J) :
    (polynomialAwayIso J R x).hom.hom (algebraMap (MvPolynomial J R) (polynomialAwayAmbient J R x) (MvPolynomial.X j)) =
      MvPolynomial.X j := by
  have h := congrArg (fun f : CommRingCat.of (MvPolynomial J R) ⟶ CommRingCat.of (polynomialOfAway J R x) =>
      f.hom (MvPolynomial.X j)) (polynomialAwayIso_readsAmbient J R x)
  exact h.trans (MvPolynomial.map_X _ _)

#print axioms polynomialOfAway_isPushout
#print axioms polynomialAwayIso_readsAmbient
#print axioms polynomialAwayIso_readsCoeff
#print axioms polynomialAwayIso_slot
end HigherReconstruction.D5Contact.HROriginalPolynomialAway
