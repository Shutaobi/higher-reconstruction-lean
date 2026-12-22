import D5GeoKMPublishedCompletedAmbientFirstLocalization

/-! Both genuine first-ratio open immersions have the same projection
to the completed original base. This statement is on the literal
principal localizations, not only on their polynomial normal forms. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedCompletedAmbientCoordinates
open CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry
open W4Universal UniversalResidual W4NativeSpecialization
open HROriginalFirstUWireSide HROriginalFirstVWireSide WireSideBaseChange
open HigherReconstruction.D5Contact.HROriginalPolynomialAway

universe u
variable {K : Type u} [Field K]
variable (c : K) (i : {z : K // z ^ 2 = -1})

theorem publishedCompletedVFirstOpenIso_base (a : Local.BaseRing c) :
    (publishedCompletedVFirstOpenIso c i).hom.hom
      (algebraMap (PublishedVCompletedAmbient c i) (PublishedCompletedVFirstOpen c i)
        (publishedVCompletedAmbientBase c i a)) =
      MvPolynomial.C (coeff (actual c i) a) := by
  have h := congrArg (fun q : CommRingCat.of (PublishedVCompletedAmbient c i) ⟶
      CommRingCat.of (PublishedCompletedAmbientFirstV c i) =>
    q.hom (MvPolynomial.C (vChartScalar c i a)))
    (polynomialAwayIso_readsAmbient (Fin 4) (KMOverlap.VChart c i) (coord (actual c i)))
  exact h.trans (MvPolynomial.map_C _ _)

theorem publishedCompletedUFirstOpenIso_base (a : Local.BaseRing c) :
    (publishedCompletedUFirstOpenIso c i).hom.hom
      (algebraMap (PublishedUCompletedAmbient c i) (PublishedCompletedUFirstOpen c i)
        (publishedUCompletedAmbientBase c i a)) =
      MvPolynomial.C (coeff (actual c i).rev a) := by
  have h := congrArg (fun q : CommRingCat.of (PublishedUCompletedAmbient c i) ⟶
      CommRingCat.of (PublishedCompletedAmbientFirstU c i) =>
    q.hom (MvPolynomial.C (sideBase (actual c i).rev a)))
    (polynomialAwayIso_readsAmbient (Fin 4) (ActualUCompletedChart c i) (coord (actual c i).rev))
  exact h.trans (MvPolynomial.map_C _ _)

theorem publishedCompletedAmbientFirstIso_base (a : Local.BaseRing c) :
    (publishedCompletedAmbientFirstIso c i).hom.hom
        (algebraMap (PublishedVCompletedAmbient c i) (PublishedCompletedVFirstOpen c i)
          (publishedVCompletedAmbientBase c i a)) =
      algebraMap (PublishedUCompletedAmbient c i) (PublishedCompletedUFirstOpen c i)
        (publishedUCompletedAmbientBase c i a) := by
  change (publishedCompletedUFirstOpenIso c i).inv.hom
    (publishedCompletedAmbientFirstReciprocal c i ((publishedCompletedVFirstOpenIso c i).hom.hom
      (algebraMap (PublishedVCompletedAmbient c i) (PublishedCompletedVFirstOpen c i)
        (publishedVCompletedAmbientBase c i a)))) = _
  rw [publishedCompletedVFirstOpenIso_base, publishedCompletedAmbientFirstReciprocal_base,
    ← publishedCompletedUFirstOpenIso_base]
  exact congrArg
    (fun q : CommRingCat.of (PublishedCompletedUFirstOpen c i) ⟶ CommRingCat.of (PublishedCompletedUFirstOpen c i) =>
      q.hom (algebraMap (PublishedUCompletedAmbient c i) (PublishedCompletedUFirstOpen c i)
        (publishedUCompletedAmbientBase c i a)))
    (publishedCompletedUFirstOpenIso c i).hom_inv_id

#print axioms publishedCompletedVFirstOpenIso_base
#print axioms publishedCompletedUFirstOpenIso_base
#print axioms publishedCompletedAmbientFirstIso_base
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedCompletedAmbientCoordinates
