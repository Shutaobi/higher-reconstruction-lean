import D5GeoKMOriginalSixCompletedNativePairRoster
import D5GeoKMOriginalNativeVVSwapLegs

/-! Genuine native reversal on the original 36 ordered intersections.
It exchanges the two actual projection legs in every case. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalSixCompletedNativePairRoster
open CategoryTheory CategoryTheory.Limits
open HigherReconstruction.D5Contact.Formal.Geometry
open HROriginalFirstUWireSide HROriginalFirstVWireSide HROriginalSixCompletedNativeRingRoster
open HROriginalKMSixChartSurfaceRingDiagram HROriginalKMSixArcPairPrincipal HROriginalKMSixPairSwapRing
universe u
variable {K : Type u} [Field K] [CharZero K]
variable (c : K) (i : {z : K // z ^ 2 = -1})

def originalSixCompletedNativePairSwap : (a b : Option (Fin 5)) →
    originalSixCompletedNativePairRing c i b a ⟶ originalSixCompletedNativePairRing c i a b
  | none, none => 𝟙 _
  | none, some _ => 𝟙 _
  | some _, none => 𝟙 _
  | some r, some s => originalNativeVVSwap c i r s

theorem originalSixCompletedNativePairSwap_involution (a b : Option (Fin 5)) :
    originalSixCompletedNativePairSwap c i a b ≫ originalSixCompletedNativePairSwap c i b a = 𝟙 _ := by
  cases a with
  | none => cases b <;> exact Category.comp_id _
  | some r =>
    cases b with
    | none => exact Category.comp_id _
    | some s => exact originalNativeVVSwap_involution c i r s

theorem originalSixCompletedNativePairSwap_reads_snd (a b : Option (Fin 5)) :
    originalSixCompletedNativePairFst c i b a ≫ originalSixCompletedNativePairSwap c i a b =
      originalSixCompletedNativePairSnd c i a b := by
  cases a with
  | none => cases b <;> exact Category.comp_id _
  | some r =>
    cases b with
    | none => exact Category.comp_id _
    | some s => exact originalNativeVVSwap_reads_second c i r s

theorem originalSixCompletedNativePairSwap_reads_fst (a b : Option (Fin 5)) :
    originalSixCompletedNativePairSnd c i b a ≫ originalSixCompletedNativePairSwap c i a b =
      originalSixCompletedNativePairFst c i a b := by
  rw [← originalSixCompletedNativePairSwap_reads_snd c i b a,
    Category.assoc, originalSixCompletedNativePairSwap_involution, Category.comp_id]

theorem originalSixCompletedNativePairSwap_old (a b : Option (Fin 5)) :
    originalSixCompletedNativePairOldLeg c i b a ≫ originalSixCompletedNativePairSwap c i a b =
      originalSixPairSwapRing K a b ≫ originalSixCompletedNativePairOldLeg c i a b := by
  cases a with
  | none => cases b <;> exact (Category.comp_id _).trans (Category.id_comp _).symm
  | some r =>
    cases b with
    | none => exact (Category.comp_id _).trans (Category.id_comp _).symm
    | some s => exact originalNativeVVSwap_old c i r s

theorem originalSixCompletedNativePairSwap_completed (a b : Option (Fin 5)) :
    originalSixCompletedNativePairBaseLeg c i b a ≫ originalSixCompletedNativePairSwap c i a b =
      originalSixCompletedNativePairBaseLeg c i a b := by
  cases a with
  | none => cases b <;> exact Category.comp_id _
  | some r =>
    cases b with
    | none => exact Category.comp_id _
    | some s => exact originalNativeVVSwap_completed c i r s

#print axioms originalSixCompletedNativePairSwap_involution
#print axioms originalSixCompletedNativePairSwap_reads_snd
#print axioms originalSixCompletedNativePairSwap_reads_fst
#print axioms originalSixCompletedNativePairSwap_old
#print axioms originalSixCompletedNativePairSwap_completed
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalSixCompletedNativePairRoster
