import D5GeoKMOriginalSixCompletedNativeTripleRoster
import D5GeoKMOriginalNativeVVVRotatePair
import D5GeoKMOriginalNativeVVToMixedSwap
import D5GeoKMOriginalSixCompletedNativePairSwap

/-! Original native rotation on all the 216 ordered triple opens,
with the actual reversed pair projection and its full cocycle. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalSixCompletedNativePairRoster
open CategoryTheory CategoryTheory.Limits
open HROriginalFirstUWireSide HROriginalFirstVWireSide
universe u
variable {K : Type u} [Field K] [CharZero K]
variable (c : K) (i : {z : K // z ^ 2 = -1})

def originalSixCompletedNativeTripleRotate : (a b d : Option (Fin 5)) →
    originalSixCompletedNativeTripleRing c i b d a ⟶ originalSixCompletedNativeTripleRing c i a b d
  | none, none, none => 𝟙 _
  | none, none, some _ => 𝟙 _
  | none, some _, none => 𝟙 _
  | none, some _, some _ => 𝟙 _
  | some _, none, none => 𝟙 _
  | some _, none, some _ => 𝟙 _
  | some _, some _, none => 𝟙 _
  | some r, some s, some t => originalNativeVVVRotate c i r s t

theorem originalSixCompletedNativeTripleRotate_pair (a b d : Option (Fin 5)) :
    originalSixCompletedNativeTripleRight c i b d a ≫ originalSixCompletedNativeTripleRotate c i a b d =
      originalSixCompletedNativePairSwap c i a b ≫ originalSixCompletedNativeTripleLeft c i a b d := by
  cases a with
  | none => cases b <;> cases d <;> exact (Category.comp_id _).trans (Category.id_comp _).symm
  | some r =>
    cases b with
    | none => cases d <;> exact (Category.comp_id _).trans (Category.id_comp _).symm
    | some s =>
      cases d with
      | none => exact (Category.comp_id _).trans (originalNativeVVToMixed_pairSwap c i r s).symm
      | some t => exact originalNativeVVVRotate_pair c i r s t

theorem originalSixCompletedNativeTripleRotate_cocycle (a b d : Option (Fin 5)) :
    originalSixCompletedNativeTripleRotate c i d a b ≫ originalSixCompletedNativeTripleRotate c i b d a ≫
      originalSixCompletedNativeTripleRotate c i a b d = 𝟙 _ := by
  cases a with
  | none => cases b <;> cases d <;> simp only [originalSixCompletedNativeTripleRotate, Category.comp_id]
  | some r =>
    cases b with
    | none => cases d <;> simp only [originalSixCompletedNativeTripleRotate, Category.comp_id]
    | some s =>
      cases d with
      | none => simp only [originalSixCompletedNativeTripleRotate, Category.comp_id]
      | some t => exact originalNativeVVVRotate_cocycle c i r s t

#print axioms originalSixCompletedNativeTripleRotate_pair
#print axioms originalSixCompletedNativeTripleRotate_cocycle
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalSixCompletedNativePairRoster
