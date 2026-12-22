import D5GeoKMOriginalNativeVVVOverWire

/-! The two marks on each restriction into the native three-pivot
union read the old replaceSlotOpen and the unchanged completion base. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalFirstVWireSide
open CategoryTheory CategoryTheory.Limits
open HigherReconstruction.D5Contact.Formal.Geometry
open OriginalRatioAmbient OriginalRatioAmbient.HROriginalSecondPivotUnion OriginalRatioAmbient.HROriginalSecondPivotBands
universe u
variable {K : Type u} [Field K] [CharZero K]
variable (c : K) (i : {z : K // z ^ 2 = -1}) (r s t : Fin 5)

omit [CharZero K] in
theorem originalNativeVVVLeft_old :
    CommRingCat.ofHom (originalNativeVVOld c i r s) ≫ originalNativeVVVLeft c i r s t =
      CommRingCat.ofHom (replaceSlotOpen K r (slotBand r s) (tripleBand r s t) Finset.subset_union_left) ≫
        CommRingCat.ofHom (originalNativeVVVOld c i r s t) :=
  originalNativeResidualRefine_old c i r (slotBand r s) (tripleBand r s t) Finset.subset_union_left

omit [CharZero K] in
theorem originalNativeVVVRight_old :
    CommRingCat.ofHom (originalNativeVVOld c i r t) ≫ originalNativeVVVRight c i r s t =
      CommRingCat.ofHom (replaceSlotOpen K r (slotBand r t) (tripleBand r s t) Finset.subset_union_right) ≫
        CommRingCat.ofHom (originalNativeVVVOld c i r s t) :=
  originalNativeResidualRefine_old c i r (slotBand r t) (tripleBand r s t) Finset.subset_union_right

omit [CharZero K] in
theorem originalNativeVVVLeft_completed :
    CommRingCat.ofHom (originalNativeVVBase c i r s) ≫ originalNativeVVVLeft c i r s t =
      CommRingCat.ofHom (originalNativeVVVBase c i r s t) := by
  change (CommRingCat.ofHom (originalFiveCompletedBase c i r) ≫ CommRingCat.ofHom (originalNativeVVFirst c i r s)) ≫
      originalNativeVVVLeft c i r s t = _
  rw [Category.assoc, originalNativeVVVLeft_chart]
  rfl

omit [CharZero K] in
theorem originalNativeVVVRight_completed :
    CommRingCat.ofHom (originalNativeVVBase c i r t) ≫ originalNativeVVVRight c i r s t =
      CommRingCat.ofHom (originalNativeVVVBase c i r s t) := by
  change (CommRingCat.ofHom (originalFiveCompletedBase c i r) ≫ CommRingCat.ofHom (originalNativeVVFirst c i r t)) ≫
      originalNativeVVVRight c i r s t = _
  rw [Category.assoc, originalNativeVVVRight_chart]
  rfl

#print axioms originalNativeVVVLeft_old
#print axioms originalNativeVVVRight_old
#print axioms originalNativeVVVLeft_completed
#print axioms originalNativeVVVRight_completed
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalFirstVWireSide
