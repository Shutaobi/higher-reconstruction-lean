import D5GeoKMOriginalSixCompletedNativePairRoster
import D5GeoKMOriginalNativeVVPairIso

/-! Canonical comparison of the 36 literal old completed-tensor
intersections against the actual native pair roster. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalSixCompletedNativePairRoster
open CategoryTheory CategoryTheory.Limits
open HigherReconstruction.D5Contact.Formal.Geometry
open HROriginalFirstUWireSide HROriginalFirstVWireSide HROriginalSixCompletedNativeRingRoster
open HROriginalKMSixChartSurfaceRingDiagram HROriginalKMSixArcPairPrincipal
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMOriginalArcChartCompletedRings
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMOriginalCompletedChartPushoutOverWire
universe u
variable {K : Type u} [Field K] [CharZero K]
variable (c : K) (i : {z : K // z ^ 2 = -1})

def originalSixCompletedNativePairIso : (a b : Option (Fin 5)) →
    CommRingCat.of (secondCompletedArcTensor c (originalSixSurfacePair K a b) i.1 i.2) ≅
      originalSixCompletedNativePairRing c i a b
  | none, none => originalSixthCompletedNativeIso c i
  | none, some r => originalMixedNoneSomeNativeIso c i r
  | some r, none => originalMixedSomeNoneNativeIso c i r
  | some r, some s => originalNativeVVPairIso c i r s

theorem originalSixCompletedNativePairIso_old (a b : Option (Fin 5)) :
    CommRingCat.ofHom (originalChartReadIntoCompletion c (originalSixSurfacePair K a b) i.1 i.2) ≫
        (originalSixCompletedNativePairIso c i a b).hom = originalSixCompletedNativePairOldLeg c i a b := by
  cases a with
  | none =>
    cases b with
    | none => exact originalSixthCompletedNativeIso_old c i
    | some s => exact originalMixedNoneSomeNativeIso_old c i s
  | some r =>
    cases b with
    | none => exact originalMixedSomeNoneNativeIso_old c i r
    | some s => exact originalNativeVVPairIso_old c i r s

#print axioms originalSixCompletedNativePairIso
#print axioms originalSixCompletedNativePairIso_old
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalSixCompletedNativePairRoster
