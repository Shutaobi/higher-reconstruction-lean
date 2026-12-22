import D5GeoKMOriginalSixCompletedNativeTripleRoster
import D5GeoKMOriginalNativeVVVPairLegReads

/-! The literal completed base arrow into each native triple
intersection, shared by both actual pair-to-triple restrictions. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalSixCompletedNativePairRoster
open CategoryTheory CategoryTheory.Limits
open HigherReconstruction.D5Contact.Formal.Geometry
open HROriginalFirstUWireSide HROriginalFirstVWireSide HROriginalSixCompletedNativeRingRoster
universe u
variable {K : Type u} [Field K] [CharZero K]
variable (c : K) (i : {z : K // z ^ 2 = -1})

def originalSixCompletedNativeTripleBaseLeg : (a b d : Option (Fin 5)) →
    CommRingCat.of (Local.BaseRing c) ⟶ originalSixCompletedNativeTripleRing c i a b d
  | none, none, none => originalSixCompletedNativeBaseLeg c i none
  | none, none, some _ => CommRingCat.ofHom (originalMixedNativeCompletedBase c i)
  | none, some _, none => CommRingCat.ofHom (originalMixedNativeCompletedBase c i)
  | none, some _, some _ => CommRingCat.ofHom (originalMixedNativeCompletedBase c i)
  | some _, none, none => CommRingCat.ofHom (originalMixedNativeCompletedBase c i)
  | some _, none, some _ => CommRingCat.ofHom (originalMixedNativeCompletedBase c i)
  | some _, some _, none => CommRingCat.ofHom (originalMixedNativeCompletedBase c i)
  | some r, some s, some t => CommRingCat.ofHom (originalNativeVVVBase c i r s t)

theorem originalSixCompletedNativeTripleLeft_base (a b d : Option (Fin 5)) :
    originalSixCompletedNativePairBaseLeg c i a b ≫ originalSixCompletedNativeTripleLeft c i a b d =
      originalSixCompletedNativeTripleBaseLeg c i a b d := by
  cases a with
  | none =>
    cases b with
    | none =>
      cases d with
      | none => exact Category.comp_id _
      | some t => exact CommRingCat.hom_ext (originalMixedNativeFromSixth_completed c i)
    | some s => cases d <;> exact Category.comp_id _
  | some r =>
    cases b with
    | none => cases d <;> exact Category.comp_id _
    | some s =>
      cases d with
      | none => exact originalNativeVVToMixed_completed c i r s
      | some t => exact originalNativeVVVLeft_completed c i r s t

theorem originalSixCompletedNativeTripleRight_base (a b d : Option (Fin 5)) :
    originalSixCompletedNativePairBaseLeg c i a d ≫ originalSixCompletedNativeTripleRight c i a b d =
      originalSixCompletedNativeTripleBaseLeg c i a b d := by
  cases a with
  | none =>
    cases d with
    | none =>
      cases b with
      | none => exact Category.comp_id _
      | some s => exact CommRingCat.hom_ext (originalMixedNativeFromSixth_completed c i)
    | some t => cases b <;> exact Category.comp_id _
  | some r =>
    cases d with
    | none => cases b <;> exact Category.comp_id _
    | some t =>
      cases b with
      | none => exact originalNativeVVToMixed_completed c i r t
      | some s => exact originalNativeVVVRight_completed c i r s t

#print axioms originalSixCompletedNativeTripleLeft_base
#print axioms originalSixCompletedNativeTripleRight_base
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalSixCompletedNativePairRoster
