import D5GeoKMOriginalPolynomialAway
import D5GeoKMPublishedCompletedAmbientFirstReciprocal
import D5GeoKMPublishedUCompletedAmbientCoordinates
import D5GeoKMPublishedVCompletedAmbientCoordinates

/-! The actual first overlap of the original smaller completed
projective ambient in its two presentations: exactly one first
ratio inverted on each side and the same four original slots. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedCompletedAmbientCoordinates
open CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry
open HROriginalFirstUWireSide HROriginalFirstVWireSide WireSideBaseChange
open HigherReconstruction.D5Contact.HROriginalPolynomialAway
universe u
variable {K : Type u} [Field K] [CharZero K]
variable (c : K) (i : {z : K // z ^ 2 = -1})

abbrev PublishedCompletedVFirstOpen := Localization.Away
  (MvPolynomial.C (σ := Fin 4) (coord (actual c i)))
abbrev PublishedCompletedUFirstOpen := Localization.Away
  (MvPolynomial.C (σ := Fin 4) (coord (actual c i).rev))

def publishedCompletedVFirstOpenIso :
    CommRingCat.of (PublishedCompletedVFirstOpen c i) ≅ CommRingCat.of (PublishedCompletedAmbientFirstV c i) :=
  polynomialAwayIso (Fin 4) (KMOverlap.VChart c i) (coord (actual c i))

def publishedCompletedUFirstOpenIso :
    CommRingCat.of (PublishedCompletedUFirstOpen c i) ≅ CommRingCat.of (PublishedCompletedAmbientFirstU c i) :=
  polynomialAwayIso (Fin 4) (ActualUCompletedChart c i) (coord (actual c i).rev)

def publishedCompletedAmbientFirstIso :
    CommRingCat.of (PublishedCompletedVFirstOpen c i) ≅ CommRingCat.of (PublishedCompletedUFirstOpen c i) :=
  publishedCompletedVFirstOpenIso c i ≪≫ (publishedCompletedAmbientFirstReciprocal c i).toCommRingCatIso ≪≫
    (publishedCompletedUFirstOpenIso c i).symm

omit [CharZero K] in
theorem publishedCompletedAmbientFirstIso_slot (j : Fin 4) :
    (publishedCompletedAmbientFirstIso c i).hom.hom
        (algebraMap (PublishedVCompletedAmbient c i) (PublishedCompletedVFirstOpen c i) (MvPolynomial.X j)) =
      algebraMap (PublishedUCompletedAmbient c i) (PublishedCompletedUFirstOpen c i) (MvPolynomial.X j) := by
  have hV : (publishedCompletedVFirstOpenIso c i).hom.hom
      (algebraMap (PublishedVCompletedAmbient c i) (PublishedCompletedVFirstOpen c i) (MvPolynomial.X j)) =
        MvPolynomial.X j := polynomialAwayIso_slot (Fin 4) (KMOverlap.VChart c i) (coord (actual c i)) j
  have hU : (publishedCompletedUFirstOpenIso c i).hom.hom
      (algebraMap (PublishedUCompletedAmbient c i) (PublishedCompletedUFirstOpen c i) (MvPolynomial.X j)) =
        MvPolynomial.X j := polynomialAwayIso_slot (Fin 4) (ActualUCompletedChart c i) (coord (actual c i).rev) j
  change (publishedCompletedUFirstOpenIso c i).inv.hom
        (publishedCompletedAmbientFirstReciprocal c i ((publishedCompletedVFirstOpenIso c i).hom.hom
          (algebraMap (PublishedVCompletedAmbient c i) (PublishedCompletedVFirstOpen c i) (MvPolynomial.X j)))) = _
  rw [hV, publishedCompletedAmbientFirstReciprocal_slot, ← hU]
  exact congrArg
    (fun f : CommRingCat.of (PublishedCompletedUFirstOpen c i) ⟶ CommRingCat.of (PublishedCompletedUFirstOpen c i) =>
      f.hom (algebraMap (PublishedUCompletedAmbient c i) (PublishedCompletedUFirstOpen c i) (MvPolynomial.X j)))
    (publishedCompletedUFirstOpenIso c i).hom_inv_id

#print axioms publishedCompletedAmbientFirstIso
#print axioms publishedCompletedAmbientFirstIso_slot
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedCompletedAmbientCoordinates
