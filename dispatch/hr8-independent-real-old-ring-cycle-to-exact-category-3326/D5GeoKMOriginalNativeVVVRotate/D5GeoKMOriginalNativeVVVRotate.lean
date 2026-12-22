import D5GeoKMOriginalVVVRotateOld
import D5GeoKMOriginalChangeLeftPushout

/-! Native completed three-pivot rotation: independently defined old
rotation, identity on the completed lower ring, and exact cocycle. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalFirstVWireSide
open CategoryTheory CategoryTheory.Limits
open HigherReconstruction.D5Contact.Formal.Geometry
open W4Universal UniversalResidual HROriginalSecondChartOriginalSurface
open HROriginalKMSixChartSurfaceRingDiagram HROriginalKMSixArcPairPrincipal
open OriginalRatioAmbient OriginalRatioAmbient.HROriginalSecondPivotUnion OriginalRatioAmbient.HROriginalSecondPivotBands
open OriginalRatioAmbient.HROriginalSecondVAtlasPairs OriginalRatioAmbient.HROriginalSecondVAtlasRawTriple
universe u
variable {K : Type u} [Field K] [CharZero K]

open HigherReconstruction.D5Contact.HROriginalChangeLeftPushout
variable (c : K) (i : {z : K // z ^ 2 = -1}) (r s t : Fin 5)

def originalNativeVVVRotate :
    CommRingCat.of (OriginalNativeVVV c i s t r) ⟶ CommRingCat.of (OriginalNativeVVV c i r s t) :=
  changeOldPushout (originalNativeVVV_isPushout c i s t r) (originalNativeVVV_isPushout c i r s t)
    (CommRingCat.ofHom (rawCycleRing K r s t)) (originalVVVRotate_over_cat K r s t)

@[reassoc]
theorem originalNativeVVVRotate_old :
    CommRingCat.ofHom (originalNativeVVVOld c i s t r) ≫ originalNativeVVVRotate c i r s t =
      CommRingCat.ofHom (rawCycleRing K r s t) ≫ CommRingCat.ofHom (originalNativeVVVOld c i r s t) :=
  changeOldPushout_old (originalNativeVVV_isPushout c i s t r) (originalNativeVVV_isPushout c i r s t)
    (CommRingCat.ofHom (rawCycleRing K r s t)) (originalVVVRotate_over_cat K r s t)

@[reassoc]
theorem originalNativeVVVRotate_completed :
    CommRingCat.ofHom (originalNativeVVVBase c i s t r) ≫ originalNativeVVVRotate c i r s t =
      CommRingCat.ofHom (originalNativeVVVBase c i r s t) :=
  changeOldPushout_base (originalNativeVVV_isPushout c i s t r) (originalNativeVVV_isPushout c i r s t)
    (CommRingCat.ofHom (rawCycleRing K r s t)) (originalVVVRotate_over_cat K r s t)

theorem originalNativeVVVRotate_cocycle :
    originalNativeVVVRotate c i t r s ≫ originalNativeVVVRotate c i s t r ≫
      originalNativeVVVRotate c i r s t = 𝟙 _ := by
  apply (originalNativeVVV_isPushout c i r s t).hom_ext
  · calc
      _ = CommRingCat.ofHom (rawCycleRing K t r s) ≫ CommRingCat.ofHom (rawCycleRing K s t r) ≫
            CommRingCat.ofHom (rawCycleRing K r s t) ≫ CommRingCat.ofHom (originalNativeVVVOld c i r s t) := by
        simp only [originalNativeVVVRotate_old_assoc, originalNativeVVVRotate_old, Category.assoc]
      _ = (CommRingCat.ofHom (rawCycleRing K t r s) ≫ CommRingCat.ofHom (rawCycleRing K s t r) ≫
            CommRingCat.ofHom (rawCycleRing K r s t)) ≫ CommRingCat.ofHom (originalNativeVVVOld c i r s t) := by
        simp only [Category.assoc]
      _ = _ := by rw [originalVVVRotate_old_cocycle, Category.id_comp, Category.comp_id]
  · rw [originalNativeVVVRotate_completed_assoc, originalNativeVVVRotate_completed_assoc,
      originalNativeVVVRotate_completed, Category.comp_id]

#print axioms originalNativeVVVRotate_old
#print axioms originalNativeVVVRotate_completed
#print axioms originalNativeVVVRotate_cocycle
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalFirstVWireSide
