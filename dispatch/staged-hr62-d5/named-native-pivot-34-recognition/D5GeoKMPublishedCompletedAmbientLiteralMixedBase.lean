import D5GeoKMPublishedCompletedAmbientLiteralMixedResidual
import D5GeoKMPublishedCompletedAmbientFirstLocalizedBase

/-! The literal iterated mixed open, after localizing first at the
actual first chart ratio and then at the product of residual ratios,
lies over the same original completed base on both sides. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedCompletedAmbientCoordinates

open HigherReconstruction.D5Contact.Formal.Geometry
open HROriginalFirstUWireSide HROriginalFirstVWireSide WireSideBaseChange
open RawProjectiveMixedSwitch
universe u
variable {K : Type u} [Field K]
variable (c : K) (i : {z : K // z ^ 2 = -1})

theorem publishedCompletedNativeFirstResidualReciprocal_base (J : Finset (Fin 4))
    (a : Local.BaseRing c) :
    publishedCompletedNativeFirstResidualReciprocal c i J
      (algebraMap (PublishedCompletedVFirstOpen c i) (PublishedCompletedVFirstResidualLiteral c i J)
        (algebraMap (PublishedVCompletedAmbient c i) (PublishedCompletedVFirstOpen c i)
          (publishedVCompletedAmbientBase c i a))) =
      algebraMap (PublishedCompletedUFirstOpen c i) (PublishedCompletedUFirstResidualLiteral c i J)
        (algebraMap (PublishedUCompletedAmbient c i) (PublishedCompletedUFirstOpen c i)
          (publishedUCompletedAmbientBase c i a)) := by
  change (publishedCompletedUFirstResidualNormalize c i J).symm
      (publishedCompletedFirstResidualReciprocal c i J
        (publishedCompletedVFirstResidualNormalize c i J
          (algebraMap (PublishedCompletedVFirstOpen c i) (PublishedCompletedVFirstResidualLiteral c i J)
            (algebraMap (PublishedVCompletedAmbient c i) (PublishedCompletedVFirstOpen c i)
              (publishedVCompletedAmbientBase c i a))))) = _
  apply (RingEquiv.symm_apply_eq (publishedCompletedUFirstResidualNormalize c i J)).2
  rw [publishedCompletedVFirstResidualNormalize_read, publishedCompletedUFirstResidualNormalize_read,
    publishedCompletedVFirstOpenIso_base, publishedCompletedUFirstOpenIso_base]
  exact publishedCompletedFirstResidualReciprocal_base c i J a

#print axioms publishedCompletedNativeFirstResidualReciprocal_base
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedCompletedAmbientCoordinates
