import D5GeoKMOriginalNativeVVVPairLegReads
import D5GeoKMOriginalNativeVVVRotate
import D5GeoKMOriginalNativeVVSwap

/-! The native three-pivot rotation carries the actual pair
restriction to the actual reversed pair map from the original atlas. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalFirstVWireSide
open CategoryTheory CategoryTheory.Limits
open HigherReconstruction.D5Contact.Formal.Geometry
open HROriginalKMSixChartSurfaceRingDiagram HROriginalKMSixPairSwapRing
open OriginalRatioAmbient OriginalRatioAmbient.HROriginalSecondPivotUnion OriginalRatioAmbient.HROriginalSecondPivotBands
universe u
variable {K : Type u} [Field K] [CharZero K]
variable (c : K) (i : {z : K // z ^ 2 = -1}) (r s t : Fin 5)

open OriginalRatioAmbient.HROriginalSecondVAtlasRawTriple

private theorem originalVVVRawRotate_pair :
    CommRingCat.ofHom (replaceSlotOpen K s (slotBand s r) (tripleBand s t r) Finset.subset_union_right) ≫
        CommRingCat.ofHom (rawCycleRing K r s t) =
      originalSixPairSwapRing K (some r) (some s) ≫
        CommRingCat.ofHom (replaceSlotOpen K r (slotBand r s) (tripleBand r s t) Finset.subset_union_left) :=
  CommRingCat.hom_ext (rawCycle_ring_fac K r s t)

theorem originalNativeVVVRotate_pair :
    originalNativeVVVRight c i s t r ≫ originalNativeVVVRotate c i r s t =
      originalNativeVVSwap c i r s ≫ originalNativeVVVLeft c i r s t := by
  apply (originalNativeVV_isPushout c i s r).hom_ext
  · calc
      _ = CommRingCat.ofHom (replaceSlotOpen K s (slotBand s r) (tripleBand s t r) Finset.subset_union_right) ≫
            CommRingCat.ofHom (rawCycleRing K r s t) ≫ CommRingCat.ofHom (originalNativeVVVOld c i r s t) := by
        rw [← Category.assoc, originalNativeVVVRight_old, Category.assoc, originalNativeVVVRotate_old]
      _ = (CommRingCat.ofHom (replaceSlotOpen K s (slotBand s r) (tripleBand s t r) Finset.subset_union_right) ≫
              CommRingCat.ofHom (rawCycleRing K r s t)) ≫ CommRingCat.ofHom (originalNativeVVVOld c i r s t) :=
        (Category.assoc _ _ _).symm
      _ = (originalSixPairSwapRing K (some r) (some s) ≫ CommRingCat.ofHom
                (replaceSlotOpen K r (slotBand r s) (tripleBand r s t) Finset.subset_union_left)) ≫
            CommRingCat.ofHom (originalNativeVVVOld c i r s t) := by
        rw [originalVVVRawRotate_pair r s t]
      _ = originalSixPairSwapRing K (some r) (some s) ≫
            (CommRingCat.ofHom (originalNativeVVOld c i r s) ≫ originalNativeVVVLeft c i r s t) := by
        rw [Category.assoc, originalNativeVVVLeft_old]
      _ = (CommRingCat.ofHom (originalNativeVVOld c i s r) ≫ originalNativeVVSwap c i r s) ≫
            originalNativeVVVLeft c i r s t := by
        rw [originalNativeVVSwap_old, Category.assoc]
      _ = _ := Category.assoc _ _ _
  · rw [← Category.assoc, originalNativeVVVRight_completed, originalNativeVVVRotate_completed,
      ← Category.assoc, originalNativeVVSwap_completed, originalNativeVVVLeft_completed]

#print axioms originalNativeVVVRotate_pair
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalFirstVWireSide
