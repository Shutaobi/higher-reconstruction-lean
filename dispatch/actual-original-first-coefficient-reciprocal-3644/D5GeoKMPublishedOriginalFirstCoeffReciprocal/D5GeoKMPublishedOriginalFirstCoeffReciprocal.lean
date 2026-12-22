import D5GeoKMPublishedCompletedUFirstCoeffPushout
import D5GeoKMPublishedCompletedVFirstCoeffPushout
import D5GeoKMNamedAssociatedLocalizationEquiv
import HROriginalKMFirstWireGlue

/-! The exact old marked coefficient principal opens used by both
completed pushouts are the two literal raw first opens. Their reciprocal
preserves the entire original Surface and sends one marked ratio to
the reciprocal of the other. No P is inverted. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedCompletedAmbientCoordinates
open HigherReconstruction.D5Contact.Formal.Geometry
open W4Universal UniversalResidual
open HROriginalFirstWire HROriginalFirstUWireSide HROriginalFirstVWireSide
open NamedPrincipalBaseChange
universe u
variable (K : Type u) [Field K]

private theorem publishedOldUFirstCoeff_mark_associated :
    Associated (publishedOldUFirstCoeffMark K)
      ((actualFirstUCutEquiv K) (fullFirstURatio K)) :=
  Associated.refl _

def publishedOldUFirstCoeffFromFull :
    FullFirstUReciprocal K ≃+* PublishedOldUFirstCoeffOpen K :=
  associatedAwayAcross (actualFirstUCutEquiv K) (fullFirstURatio K)
    (publishedOldUFirstCoeffMark K) (publishedOldUFirstCoeff_mark_associated K)

theorem publishedOldUFirstCoeffFromFull_read (a : FirstUProductCut K) :
    publishedOldUFirstCoeffFromFull K (fullFirstURead K a) =
      publishedOldUFirstCoeffOpenRead K (actualFirstUCutEquiv K a) :=
  associatedAwayAcross_read (actualFirstUCutEquiv K) (fullFirstURatio K)
    (publishedOldUFirstCoeffMark K) (publishedOldUFirstCoeff_mark_associated K) a

private theorem publishedOldVFirstCoeff_mark_associated :
    Associated (publishedOldVFirstCoeffMark K)
      ((actualFirstVCutEquiv K) (fullFirstVRatio K)) :=
  Associated.refl _

def publishedOldVFirstCoeffFromFull :
    FullFirstVReciprocal K ≃+* PublishedOldVFirstCoeffOpen K :=
  associatedAwayAcross (actualFirstVCutEquiv K) (fullFirstVRatio K)
    (publishedOldVFirstCoeffMark K) (publishedOldVFirstCoeff_mark_associated K)

theorem publishedOldVFirstCoeffFromFull_read (a : FirstVProductCut K) :
    publishedOldVFirstCoeffFromFull K (fullFirstVRead K a) =
      publishedOldVFirstCoeffOpenRead K (actualFirstVCutEquiv K a) :=
  associatedAwayAcross_read (actualFirstVCutEquiv K) (fullFirstVRatio K)
    (publishedOldVFirstCoeffMark K) (publishedOldVFirstCoeff_mark_associated K) a

def publishedOldFirstCoeffReciprocal :
    PublishedOldUFirstCoeffOpen K ≃+* PublishedOldVFirstCoeffOpen K :=
  ((publishedOldUFirstCoeffFromFull K).symm.trans
    (actualFirstFullWireOverlapEquiv K)).trans (publishedOldVFirstCoeffFromFull K)

theorem publishedOldFirstCoeffReciprocal_wire (a : HROriginalWireBase.Surface K) :
    publishedOldFirstCoeffReciprocal K (publishedOldUFirstCoeffSurface K a) =
      publishedOldVFirstCoeffSurface K a := by
  have hu : publishedOldUFirstCoeffFromFull K (fullFirstURead K (HROriginalWireBase.uRead K a)) =
      publishedOldUFirstCoeffSurface K a :=
    publishedOldUFirstCoeffFromFull_read K (HROriginalWireBase.uRead K a)
  have hv : publishedOldVFirstCoeffFromFull K (fullFirstVRead K (HROriginalWireBase.vRead K a)) =
      publishedOldVFirstCoeffSurface K a :=
    publishedOldVFirstCoeffFromFull_read K (HROriginalWireBase.vRead K a)
  change publishedOldVFirstCoeffFromFull K (actualFirstFullWireOverlapEquiv K
    ((publishedOldUFirstCoeffFromFull K).symm (publishedOldUFirstCoeffSurface K a))) = _
  rw [← hu, RingEquiv.symm_apply_apply]
  exact (congrArg (publishedOldVFirstCoeffFromFull K)
    (DFunLike.congr_fun (actual_common_base_ring K) a)).trans hv

theorem publishedOldFirstCoeffReciprocal_mark_product :
    publishedOldFirstCoeffReciprocal K (publishedOldUFirstCoeffOpenRead K (publishedOldUFirstCoeffMark K)) *
      publishedOldVFirstCoeffOpenRead K (publishedOldVFirstCoeffMark K) = 1 := by
  have hu : publishedOldUFirstCoeffFromFull K (fullFirstURawRead K (firstFullWireRatio K)) =
      publishedOldUFirstCoeffOpenRead K (publishedOldUFirstCoeffMark K) :=
    publishedOldUFirstCoeffFromFull_read K (fullFirstURatio K)
  have hv : publishedOldVFirstCoeffFromFull K (fullFirstVRawRead K (firstFullWireRatio K)) =
      publishedOldVFirstCoeffOpenRead K (publishedOldVFirstCoeffMark K) :=
    publishedOldVFirstCoeffFromFull_read K (fullFirstVRatio K)
  rw [← hu, ← hv]
  change publishedOldVFirstCoeffFromFull K (actualFirstFullWireOverlapEquiv K
      ((publishedOldUFirstCoeffFromFull K).symm (publishedOldUFirstCoeffFromFull K
        (fullFirstURawRead K (firstFullWireRatio K))))) *
      publishedOldVFirstCoeffFromFull K (fullFirstVRawRead K (firstFullWireRatio K)) = 1
  rw [RingEquiv.symm_apply_apply, actualFirstFullWireOverlapEquiv_ratio, ← map_mul]
  have h := (mul_comm _ _).trans (fullFirstV_mul_inverse K)
  rw [h, map_one]

theorem publishedOldFirstCoeffReciprocal_reverse_mark_product :
    (publishedOldFirstCoeffReciprocal K).symm
      (publishedOldVFirstCoeffOpenRead K (publishedOldVFirstCoeffMark K)) *
        publishedOldUFirstCoeffOpenRead K (publishedOldUFirstCoeffMark K) = 1 := by
  have h := congrArg (publishedOldFirstCoeffReciprocal K).symm
    (publishedOldFirstCoeffReciprocal_mark_product K)
  rw [map_mul, RingEquiv.symm_apply_apply, map_one] at h
  exact (mul_comm _ _).trans h

#print axioms publishedOldUFirstCoeffFromFull_read
#print axioms publishedOldVFirstCoeffFromFull_read
#print axioms publishedOldFirstCoeffReciprocal_wire
#print axioms publishedOldFirstCoeffReciprocal_mark_product
#print axioms publishedOldFirstCoeffReciprocal_reverse_mark_product
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedCompletedAmbientCoordinates
