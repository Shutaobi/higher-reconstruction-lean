import HROriginalKMSecondPivotCommon
import HROriginalKMSecondSixthSpec
import HROriginalKMFirstCommonPuLeg
import D5GeoKMUniversalFirstActualVCutEquiv

/-!
# The six actual second-chart maps to the same first wire scheme

Five charts come from the original v cut and the sixth is over the
literal original Pu chart. On each actual v/sixth common scheme, equality
of the two maps to the first graph follows from both named original
coordinate legs and the true cartesian square. This is the base
compatibility required to glue the second graph over the first.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalSecondToFirst

open W4Universal UniversalResidual
open HROriginalFirstWire HROriginalFirstRefinement HROriginalSecondPivotCommon
open HROriginalSecondPivotSpec HROriginalSecondSixthSpec

universe u

noncomputable section

variable (K : Type u) [Field K] [CharZero K]

def oldVCutIso : Spec (.of (OldVChart K)) ≅ Spec (.of (FirstVProductCut K)) where
  hom := Spec.map (actualFirstVCutEquiv K).toCommRingCatIso.hom
  inv := Spec.map (actualFirstVCutEquiv K).toCommRingCatIso.inv
  hom_inv_id := by rw [← Spec.map_comp, Iso.inv_hom_id, Spec.map_id]
  inv_hom_id := by rw [← Spec.map_comp, Iso.hom_inv_id, Spec.map_id]

def chart : Option (Fin 5) → Scheme.{u}
  | none => Spec (.of (OldUPrincipal K))
  | some r => Spec (.of (EAt K r))

def chartToFirst : (j : Option (Fin 5)) → chart K j ⟶ firstWire K
  | none => puIntoWire K
  | some r => pivotToV K r ≫ (oldVCutIso K).hom ≫ vIntoWire K

theorem original_v_quotient_reads_first (r : Fin 5) :
    (pivotSpecIso K r).hom ≫ pivotClosureToAmbient K r ≫ ambientFrameToV K ≫
      (oldVCutIso K).hom ≫ vIntoWire K = chartToFirst K (some r) := by
  simpa only [Category.assoc, chartToFirst] using
    congrArg (fun f => f ≫ (oldVCutIso K).hom ≫ vIntoWire K) (pivotSpecIso_reads_original_v K r)

theorem original_sixth_quotient_reads_first :
    (sixthSpecIso K).hom ≫ (sixthSpecIso K).inv ≫ puIntoWire K = chartToFirst K none := by
  rw [Iso.hom_inv_id_assoc]
  rfl

omit [CharZero K] in
theorem commonToOldV_reads_the_actual_v_cut :
    commonToOldV K ≫ (oldVCutIso K).hom = oldVDenseUToVWire K := by
  have h : (actualFirstVCutEquiv K).toCommRingCatIso.hom =
      CommRingCat.ofHom (actualFirstVCutEquiv K).toRingHom := rfl
  simp only [commonToOldV, oldVCutIso, oldVDenseUToVWire, ← Spec.map_comp,
    CommRingCat.ofHom_comp, h]

theorem original_common_same_first_map (r : Fin 5) :
    commonToPivot K r ≫ chartToFirst K (some r) = oldVDenseUToPu K ≫ chartToFirst K none := by
  change commonToPivot K r ≫ pivotToV K r ≫ (oldVCutIso K).hom ≫ vIntoWire K =
    oldVDenseUToPu K ≫ puIntoWire K
  calc
    _ = commonToOldV K ≫ (oldVCutIso K).hom ≫ vIntoWire K := by
      simpa only [Category.assoc] using
        congrArg (fun m => m ≫ (oldVCutIso K).hom ≫ vIntoWire K) (pivotCommon_reads_original_v K r)
    _ = oldVDenseUToVWire K ≫ vIntoWire K := by
      rw [← Category.assoc, commonToOldV_reads_the_actual_v_cut]
    _ = (oldVDenseUToOriginalCommon K).hom ≫ commonVPuToV K ≫ vIntoWire K := by
      rw [← Category.assoc, oldVDenseUToOriginalCommon_reads_v]
    _ = (oldVDenseUToOriginalCommon K).hom ≫ commonVPuToPu K ≫ puIntoWire K := by
      rw [← (commonVPu_actual_intersection K).w]
    _ = _ := by
      rw [← Category.assoc, oldVDenseUToOriginalCommon_reads_u]

end

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalSecondToFirst

open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalSecondToFirst

#print axioms original_v_quotient_reads_first
#print axioms original_sixth_quotient_reads_first
#print axioms commonToOldV_reads_the_actual_v_cut
#print axioms original_common_same_first_map
