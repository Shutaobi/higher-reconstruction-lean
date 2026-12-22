import D5GeoKMPublishedCompletedAmbientFirstLocalization

/-! The actual first-overlap comparison reads the original marked
chart coordinate as the reciprocal of the other chart's coordinate,
on the exact two polynomial localizations, before imposing q. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedCompletedAmbientCoordinates
open CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry
open HROriginalFirstUWireSide HROriginalFirstVWireSide WireSideBaseChange
open HigherReconstruction.D5Contact.HROriginalPolynomialAway
universe u
variable {K : Type u} [Field K] [CharZero K]
variable (c : K) (i : {z : K // z ^ 2 = -1})

theorem publishedCompletedVFirstOpenIso_firstCoord :
    (publishedCompletedVFirstOpenIso c i).hom.hom
        (algebraMap (PublishedVCompletedAmbient c i) (PublishedCompletedVFirstOpen c i)
          (MvPolynomial.C (coord (actual c i)))) =
      MvPolynomial.C (gen (actual c i)) := by
  have h := congrArg (fun a : CommRingCat.of (PublishedVCompletedAmbient c i) ⟶
      CommRingCat.of (PublishedCompletedAmbientFirstV c i) => a.hom (MvPolynomial.C (coord (actual c i))))
    (polynomialAwayIso_readsAmbient (Fin 4) (KMOverlap.VChart c i) (coord (actual c i)))
  exact h.trans (MvPolynomial.map_C _ _)

theorem publishedCompletedUFirstOpenIso_firstCoord :
    (publishedCompletedUFirstOpenIso c i).hom.hom
        (algebraMap (PublishedUCompletedAmbient c i) (PublishedCompletedUFirstOpen c i)
          (MvPolynomial.C (coord (actual c i).rev))) =
      MvPolynomial.C (gen (actual c i).rev) := by
  have h := congrArg (fun a : CommRingCat.of (PublishedUCompletedAmbient c i) ⟶
      CommRingCat.of (PublishedCompletedAmbientFirstU c i) => a.hom (MvPolynomial.C (coord (actual c i).rev)))
    (polynomialAwayIso_readsAmbient (Fin 4) (ActualUCompletedChart c i) (coord (actual c i).rev))
  exact h.trans (MvPolynomial.map_C _ _)

private theorem publishedCompletedAmbientFirstIso_overU :
    (publishedCompletedAmbientFirstIso c i).hom ≫ (publishedCompletedUFirstOpenIso c i).hom =
      (publishedCompletedVFirstOpenIso c i).hom ≫ (publishedCompletedAmbientFirstReciprocal c i).toCommRingCatIso.hom := by
  simp only [publishedCompletedAmbientFirstIso, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]

theorem publishedCompletedAmbientFirstIso_firstCoord :
    (publishedCompletedUFirstOpenIso c i).hom.hom ((publishedCompletedAmbientFirstIso c i).hom.hom
        (algebraMap (PublishedVCompletedAmbient c i) (PublishedCompletedVFirstOpen c i)
          (MvPolynomial.C (coord (actual c i))))) =
      MvPolynomial.C (recipGen (actual c i).rev) := by
  have h := congrArg (fun a : CommRingCat.of (PublishedCompletedVFirstOpen c i) ⟶
      CommRingCat.of (PublishedCompletedAmbientFirstU c i) =>
      a.hom (algebraMap (PublishedVCompletedAmbient c i) (PublishedCompletedVFirstOpen c i)
        (MvPolynomial.C (coord (actual c i))))) (publishedCompletedAmbientFirstIso_overU c i)
  exact h.trans ((congrArg (publishedCompletedAmbientFirstReciprocal c i) (publishedCompletedVFirstOpenIso_firstCoord c i)).trans
    (publishedCompletedAmbientFirstReciprocal_gen c i))

#print axioms publishedCompletedVFirstOpenIso_firstCoord
#print axioms publishedCompletedUFirstOpenIso_firstCoord
#print axioms publishedCompletedAmbientFirstIso_firstCoord
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedCompletedAmbientCoordinates
