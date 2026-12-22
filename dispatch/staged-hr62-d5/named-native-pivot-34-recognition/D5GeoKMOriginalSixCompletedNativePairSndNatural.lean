import D5GeoKMOriginalSixCompletedNativePairTensorIso
import D5GeoKMOriginalSixthSelfPairIdentities
import D5GeoKMOriginalNativeMixedCompletedPairSixthNatural
import D5GeoKMOriginalNativeMixedCompletedPairPivotNatural
import D5GeoKMOriginalNativeVVSecondNatural

/-! The original 36 completed pair tensors and the native pair
rings preserve their actual ordered snd projection over the
same original contraction target. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalSixCompletedNativePairRoster
open CategoryTheory CategoryTheory.Limits
open HigherReconstruction.D5Contact.Formal.Geometry
open HROriginalFirstUWireSide HROriginalFirstVWireSide HROriginalSixCompletedNativeRingRoster
open HROriginalKMSixChartSurfaceRingDiagram HROriginalKMSixArcPairPrincipal
open HROriginalKMSixCompletedPairPrincipal HROriginalKMSixCompletedPairSwap
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMOriginalArcChartCompletedRings
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMOriginalArcChartFunctorLaws
universe u
variable {K : Type u} [Field K] [CharZero K]
variable (c : K) (i : {z : K // z ^ 2 = -1})

theorem originalSixCompletedNativePairSnd_natural (a b : Option (Fin 5)) :
    (originalSixCompletedNativeRingIso c i b).hom ≫ originalSixCompletedNativePairSnd c i a b =
      CommRingCat.ofHom (originalSixCompletedPairSndMap K c a b i.1 i.2) ≫
        (originalSixCompletedNativePairIso c i a b).hom := by
  cases a with
  | none =>
    cases b with
    | none =>
      change (originalSixthCompletedNativeIso c i).hom ≫ 𝟙 _ =
        CommRingCat.ofHom (originalSixCompletedPairSndMap K c none none i.1 i.2) ≫
          (originalSixthCompletedNativeIso c i).hom
      rw [originalSixthSelfTensorSnd, Category.comp_id, Category.id_comp]
    | some s => exact originalMixedNoneSome_pivot_natural c i s
  | some r =>
    cases b with
    | none => exact originalMixedSomeNone_sixth_natural c i r
    | some s => exact originalNativeVVSecond_natural c i r s

#print axioms originalSixCompletedNativePairSnd_natural
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalSixCompletedNativePairRoster
