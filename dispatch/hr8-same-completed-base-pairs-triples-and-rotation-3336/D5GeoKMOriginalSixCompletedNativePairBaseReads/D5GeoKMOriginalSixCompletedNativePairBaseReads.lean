import D5GeoKMOriginalSixCompletedNativePairSwap

/-! Both native pair projections pull back the very same completed
base map on the original 36 ordered intersections. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalSixCompletedNativePairRoster
open CategoryTheory CategoryTheory.Limits
open HigherReconstruction.D5Contact.Formal.Geometry
open HROriginalFirstUWireSide HROriginalFirstVWireSide HROriginalSixCompletedNativeRingRoster
universe u
variable {K : Type u} [Field K] [CharZero K]
variable (c : K) (i : {z : K // z ^ 2 = -1})

theorem originalSixCompletedNativePairFst_base (a b : Option (Fin 5)) :
    originalSixCompletedNativeBaseLeg c i a ≫ originalSixCompletedNativePairFst c i a b =
      originalSixCompletedNativePairBaseLeg c i a b := by
  cases a with
  | none =>
    cases b with
    | none => exact Category.comp_id _
    | some s => exact CommRingCat.hom_ext (originalMixedNativeFromSixth_completed c i)
  | some r =>
    cases b with
    | none => exact CommRingCat.hom_ext (actualMixedNativePivotRead_completed c i r)
    | some s => rfl

theorem originalSixCompletedNativePairSnd_base (a b : Option (Fin 5)) :
    originalSixCompletedNativeBaseLeg c i b ≫ originalSixCompletedNativePairSnd c i a b =
      originalSixCompletedNativePairBaseLeg c i a b := by
  rw [← originalSixCompletedNativePairSwap_reads_snd c i a b, ← Category.assoc,
    originalSixCompletedNativePairFst_base, originalSixCompletedNativePairSwap_completed]

#print axioms originalSixCompletedNativePairFst_base
#print axioms originalSixCompletedNativePairSnd_base
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalSixCompletedNativePairRoster
