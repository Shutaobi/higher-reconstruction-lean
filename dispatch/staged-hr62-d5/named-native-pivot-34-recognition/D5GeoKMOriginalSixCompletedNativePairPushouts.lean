import D5GeoKMOriginalSixCompletedNativePairRoster

/-! All 36 actual native completed pair rings have their own
pushouts over the original independently constructed wire base. -/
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

theorem originalSixCompletedNativePair_isPushout (a b : Option (Fin 5)) :
    IsPushout (CommRingCat.ofHom (originalSixSurfacePair K a b))
      (CommRingCat.ofHom (wireToActualCompletedTarget c i.1 i.2))
      (originalSixCompletedNativePairOldLeg c i a b) (originalSixCompletedNativePairBaseLeg c i a b) := by
  cases a with
  | none =>
    cases b with
    | none => exact originalSixthCompleted_isPushout_overWire c i
    | some s => exact originalMixedNoneSome_completed_isPushout c i s
  | some r =>
    cases b with
    | none => exact originalMixedSomeNone_completed_isPushout c i r
    | some s => exact originalNativeVV_isPushout c i r s

#print axioms originalSixCompletedNativePair_isPushout
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalSixCompletedNativePairRoster
