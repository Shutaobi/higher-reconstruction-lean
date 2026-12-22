import D5GeoKMOriginalSlotProductLocalizationEquiv
import D5GeoKMPublishedCompletedAmbientMixedResidual
import D5GeoKMPublishedCompletedAmbientFirstLocalization

/-! The two genuine smaller completed ambient mixed chart overlaps:
first the literal first-ratio principal open, then the common marked
residual principal open. Their identifications with the normalized
ambient commute with each exact read from the original first open. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedCompletedAmbientCoordinates
open CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry
open HROriginalFirstUWireSide HROriginalFirstVWireSide WireSideBaseChange
open HigherReconstruction.D5Contact.HROriginalPolynomialAway
open RawProjectiveMixedSwitch

universe u
variable {K : Type u} [Field K]
variable (c : K) (i : {z : K // z ^ 2 = -1})

def publishedCompletedVFirstSlot (j : Fin 4) : PublishedCompletedVFirstOpen c i :=
  algebraMap (PublishedVCompletedAmbient c i) (PublishedCompletedVFirstOpen c i)
    (MvPolynomial.X j)

private theorem publishedCompletedVFirstRingIso_slot (j : Fin 4) :
    explicitCommRingIsoEquiv (publishedCompletedVFirstOpenIso c i)
      (publishedCompletedVFirstSlot c i j) = MvPolynomial.X j :=
  polynomialAwayIso_slot (Fin 4) (KMOverlap.VChart c i) (coord (actual c i)) j

abbrev PublishedCompletedVFirstResidualLiteral (J : Finset (Fin 4)) :=
  Localization.Away (slotProduct (publishedCompletedVFirstSlot c i) J)

def publishedCompletedVFirstResidualNormalize (J : Finset (Fin 4)) :
    PublishedCompletedVFirstResidualLiteral c i J ≃+*
      PublishedCompletedFirstVResidualOverlap c i J :=
  slotProductLocalizationEquiv (publishedCompletedVFirstSlot c i)
    (explicitCommRingIsoEquiv (publishedCompletedVFirstOpenIso c i))
    (publishedCompletedVFirstRingIso_slot c i) J

theorem publishedCompletedVFirstResidualNormalize_read (J : Finset (Fin 4))
    (a : PublishedCompletedVFirstOpen c i) :
    publishedCompletedVFirstResidualNormalize c i J
        (algebraMap (PublishedCompletedVFirstOpen c i)
          (PublishedCompletedVFirstResidualLiteral c i J) a) =
      openRead (Overlap (actual c i)) J ((publishedCompletedVFirstOpenIso c i).hom.hom a) :=
  slotProductLocalizationEquiv_read (publishedCompletedVFirstSlot c i)
    (explicitCommRingIsoEquiv (publishedCompletedVFirstOpenIso c i))
    (publishedCompletedVFirstRingIso_slot c i) J a

def publishedCompletedUFirstSlot (j : Fin 4) : PublishedCompletedUFirstOpen c i :=
  algebraMap (PublishedUCompletedAmbient c i) (PublishedCompletedUFirstOpen c i)
    (MvPolynomial.X j)

private theorem publishedCompletedUFirstRingIso_slot (j : Fin 4) :
    explicitCommRingIsoEquiv (publishedCompletedUFirstOpenIso c i)
      (publishedCompletedUFirstSlot c i j) = MvPolynomial.X j :=
  polynomialAwayIso_slot (Fin 4) (ActualUCompletedChart c i) (coord ((actual c i).rev)) j

abbrev PublishedCompletedUFirstResidualLiteral (J : Finset (Fin 4)) :=
  Localization.Away (slotProduct (publishedCompletedUFirstSlot c i) J)

def publishedCompletedUFirstResidualNormalize (J : Finset (Fin 4)) :
    PublishedCompletedUFirstResidualLiteral c i J ≃+*
      PublishedCompletedFirstUResidualOverlap c i J :=
  slotProductLocalizationEquiv (publishedCompletedUFirstSlot c i)
    (explicitCommRingIsoEquiv (publishedCompletedUFirstOpenIso c i))
    (publishedCompletedUFirstRingIso_slot c i) J

theorem publishedCompletedUFirstResidualNormalize_read (J : Finset (Fin 4))
    (a : PublishedCompletedUFirstOpen c i) :
    publishedCompletedUFirstResidualNormalize c i J
        (algebraMap (PublishedCompletedUFirstOpen c i)
          (PublishedCompletedUFirstResidualLiteral c i J) a) =
      openRead (Overlap ((actual c i).rev)) J ((publishedCompletedUFirstOpenIso c i).hom.hom a) :=
  slotProductLocalizationEquiv_read (publishedCompletedUFirstSlot c i)
    (explicitCommRingIsoEquiv (publishedCompletedUFirstOpenIso c i))
    (publishedCompletedUFirstRingIso_slot c i) J a

def publishedCompletedNativeFirstResidualReciprocal (J : Finset (Fin 4)) :
    PublishedCompletedVFirstResidualLiteral c i J ≃+*
      PublishedCompletedUFirstResidualLiteral c i J :=
  ((publishedCompletedVFirstResidualNormalize c i J).trans
    (publishedCompletedFirstResidualReciprocal c i J)).trans
      (publishedCompletedUFirstResidualNormalize c i J).symm

theorem publishedCompletedNativeFirstResidualReciprocal_slot (J : Finset (Fin 4)) (j : Fin 4) :
    publishedCompletedNativeFirstResidualReciprocal c i J
        (algebraMap (PublishedCompletedVFirstOpen c i)
          (PublishedCompletedVFirstResidualLiteral c i J) (publishedCompletedVFirstSlot c i j)) =
      algebraMap (PublishedCompletedUFirstOpen c i)
        (PublishedCompletedUFirstResidualLiteral c i J) (publishedCompletedUFirstSlot c i j) := by
  change (publishedCompletedUFirstResidualNormalize c i J).symm
      (publishedCompletedFirstResidualReciprocal c i J
        (publishedCompletedVFirstResidualNormalize c i J
          (algebraMap (PublishedCompletedVFirstOpen c i)
            (PublishedCompletedVFirstResidualLiteral c i J) (publishedCompletedVFirstSlot c i j)))) = _
  apply (RingEquiv.symm_apply_eq (publishedCompletedUFirstResidualNormalize c i J)).2
  rw [publishedCompletedVFirstResidualNormalize_read, publishedCompletedUFirstResidualNormalize_read]
  change publishedCompletedFirstResidualReciprocal c i J
      (openRead (Overlap (actual c i)) J
        (explicitCommRingIsoEquiv (publishedCompletedVFirstOpenIso c i) (publishedCompletedVFirstSlot c i j))) =
    openRead (Overlap (actual c i).rev) J
      (explicitCommRingIsoEquiv (publishedCompletedUFirstOpenIso c i) (publishedCompletedUFirstSlot c i j))
  rw [publishedCompletedVFirstRingIso_slot, publishedCompletedUFirstRingIso_slot]
  exact publishedCompletedFirstResidualReciprocal_slot c i J j

#print axioms publishedCompletedVFirstResidualNormalize_read
#print axioms publishedCompletedUFirstResidualNormalize_read
#print axioms publishedCompletedNativeFirstResidualReciprocal_slot
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedCompletedAmbientCoordinates
