import D5GeoKMOriginalSixCompletedNativeTripleRoster
import D5GeoKMOriginalNativeVVVPairPushout
import D5GeoKMOriginalSixCompletedMixedTriplePushout

/-! The actual native rings are the categorical pushouts for all 216
triple intersections, preserving their two independent projections. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalSixCompletedNativePairRoster
open CategoryTheory CategoryTheory.Limits
open HROriginalFirstUWireSide HROriginalFirstVWireSide
open HigherReconstruction.D5Contact.HROriginalPrincipalPairEpi
universe u
variable {K : Type u} [Field K] [CharZero K]
variable (c : K) (i : {z : K // z ^ 2 = -1})

theorem originalSixCompletedNativeTriple_isPushout (a b d : Option (Fin 5)) :
    IsPushout (originalSixCompletedNativePairFst c i a b) (originalSixCompletedNativePairFst c i a d)
      (originalSixCompletedNativeTripleLeft c i a b d) (originalSixCompletedNativeTripleRight c i a b d) := by
  cases a with
  | none =>
    cases b with
    | none =>
      cases d with
      | none => exact pushoutOfEpiFactor (𝟙 _) (𝟙 _) (𝟙 _) (Category.id_comp _)
      | some t => exact pushoutOfEpiFactor (𝟙 _) (originalSixCompletedNativePairFst c i none (some t)) _ (Category.id_comp _)
    | some s =>
      cases d with
      | none =>
        exact (pushoutOfEpiFactor (𝟙 _) (originalSixCompletedNativePairFst c i none (some s)) _ (Category.id_comp _)).flip
      | some t => exact originalNativeMixedTriple_center_sixth_isPushout c i s t
  | some r =>
    cases b with
    | none =>
      cases d with
      | none => exact originalNativeMixedTriple_two_sixth_isPushout c i r
      | some t => exact (originalNativeMixedTriple_center_pivot_isPushout c i r t).flip
    | some s =>
      cases d with
      | none => exact originalNativeMixedTriple_center_pivot_isPushout c i r s
      | some t => exact originalNativeVVV_isPairPushout c i r s t

#print axioms originalSixCompletedNativeTriple_isPushout
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalSixCompletedNativePairRoster
