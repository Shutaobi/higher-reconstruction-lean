import D5ActualKMSpinPlusMixedV2LineAwayToMixed
import D5GeoKMNamedPrincipalLocalizationPushout

/-! In actual V₂ principal coordinates the original mixed cut
factors through the ordinary localization of the actual V₂ axis. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.NamedPrincipalBaseChange
universe u
variable (K : Type u) [Field K] [CharZero K]

abbrev ActualKMSpinPlusMixedV2WallStd :=
  Localization.Away (actualKMSpinPlusMixedWallV2Denom K)

abbrev ActualKMSpinPlusMixedV2LineStd :=
  Localization.Away (actualKMSpinPlusMixedV2LineDenom K)

def actualKMSpinPlusMixedV2LineStdCut :
    ActualKMSpinPlusMixedV2WallStd K →+* ActualKMSpinPlusMixedV2LineStd K :=
  localizeAlong (actualKMSpinPlusWallV2PlaneAxis K) (actualKMSpinPlusMixedWallV2Denom K)

theorem actualKMSpinPlusMixedV2LineStdCut_reads (a : ActualKMSpinPlusWallVPlane K) :
    actualKMSpinPlusMixedV2LineStdCut K (algebraMap _ _ a) =
      algebraMap _ _ (actualKMSpinPlusWallV2PlaneAxis K a) :=
  localizeAlong_read (actualKMSpinPlusWallV2PlaneAxis K) (actualKMSpinPlusMixedWallV2Denom K) a

theorem actualKMSpinPlusMixedWallLineCut_standardV2 :
    (actualKMSpinPlusMixedV2LineAwayToMixed K).comp (actualKMSpinPlusMixedV2LineStdCut K) =
      (actualKMSpinPlusMixedWallLineCut K).comp (actualKMSpinPlusMixedWallV2PrincipalEquiv K).toRingHom := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (actualKMSpinPlusMixedWallV2Denom K))
  apply RingHom.ext
  intro a
  change actualKMSpinPlusMixedV2LineAwayToMixed K
      (actualKMSpinPlusMixedV2LineStdCut K (algebraMap _ _ a)) =
    actualKMSpinPlusMixedWallLineCut K (actualKMSpinPlusMixedWallV2PrincipalEquiv K (algebraMap _ _ a))
  rw [actualKMSpinPlusMixedV2LineStdCut_reads,actualKMSpinPlusMixedV2LineAwayToMixed_reads,
    actualKMSpinPlusMixedWallV2PrincipalEquiv_reads]
  exact (RingHom.congr_fun (actualKMSpinPlusMixedWallLineCut_reads_V2 K) a).symm

#print axioms actualKMSpinPlusMixedV2LineStdCut_reads
#print axioms actualKMSpinPlusMixedWallLineCut_standardV2
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
