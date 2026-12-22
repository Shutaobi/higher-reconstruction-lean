import D5GeoKMOriginalSixCompletedNativeRingRoster
import D5GeoKMOriginalNativeMixedCompletedPairIso
import D5GeoKMOriginalNativeMixedCompletedVProjection
import D5GeoKMOriginalNativeMixedCompletedSixthLeg
import D5GeoKMOriginalNativeVVSecondLeg

/-! The native completed pair rings of the original six charts.
This is the same 36-entry ring diagram: the sixth self-overlap is
the whole named sixth chart, not its reciprocal V open. -/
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

def originalSixCompletedNativePairRing : Option (Fin 5) → Option (Fin 5) → CommRingCat.{u}
  | none, none => originalSixCompletedNativeRing c i none
  | none, some _ => CommRingCat.of (ActualCompletedVNativeMixed c i)
  | some _, none => CommRingCat.of (ActualCompletedVNativeMixed c i)
  | some r, some s => CommRingCat.of (OriginalNativeVV c i r s)

def originalSixCompletedNativePairOldLeg : (a b : Option (Fin 5)) →
    originalSixPairRing K a b ⟶ originalSixCompletedNativePairRing c i a b
  | none, none => originalSixCompletedNativeOldLeg c i none
  | none, some _ => CommRingCat.ofHom (originalMixedNativeCommonRead c i)
  | some _, none => CommRingCat.ofHom (originalMixedNativeCommonRead c i)
  | some r, some s => CommRingCat.ofHom (originalNativeVVOld c i r s)

def originalSixCompletedNativePairBaseLeg : (a b : Option (Fin 5)) →
    CommRingCat.of (Local.BaseRing c) ⟶ originalSixCompletedNativePairRing c i a b
  | none, none => originalSixCompletedNativeBaseLeg c i none
  | none, some _ => CommRingCat.ofHom (originalMixedNativeCompletedBase c i)
  | some _, none => CommRingCat.ofHom (originalMixedNativeCompletedBase c i)
  | some r, some s => CommRingCat.ofHom (originalNativeVVBase c i r s)

def originalSixCompletedNativePairFst : (a b : Option (Fin 5)) →
    originalSixCompletedNativeRing c i a ⟶ originalSixCompletedNativePairRing c i a b
  | none, none => 𝟙 _
  | none, some _ => CommRingCat.ofHom (originalMixedNativeFromSixth c i)
  | some r, none => CommRingCat.ofHom (actualMixedNativePivotRead c i r)
  | some r, some s => CommRingCat.ofHom (originalNativeVVFirst c i r s)

def originalSixCompletedNativePairSnd : (a b : Option (Fin 5)) →
    originalSixCompletedNativeRing c i b ⟶ originalSixCompletedNativePairRing c i a b
  | none, none => 𝟙 _
  | none, some r => CommRingCat.ofHom (actualMixedNativePivotRead c i r)
  | some _, none => CommRingCat.ofHom (originalMixedNativeFromSixth c i)
  | some r, some s => CommRingCat.ofHom (originalNativeVVSecond c i r s)

#print axioms originalSixCompletedNativePairFst
#print axioms originalSixCompletedNativePairSnd
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalSixCompletedNativePairRoster
