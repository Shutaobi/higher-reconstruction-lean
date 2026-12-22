import D5GeoKMOriginalFiveCompletedResidualNativeIso
import D5GeoKMOriginalSixthCompletedNativeIso
import HROriginalKMSixArcPairPrincipal

/-! One literal Option(Fin 5) comparison for the whole-ring charts of
the actual two-step completed six-atlas. It reads both the original
chart and the completed base on every slot, and retains the marked
p/q or Pu. It is not a global gluing or descent assertion. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalSixCompletedNativeRingRoster
open CategoryTheory CategoryTheory.Limits
open HigherReconstruction.D5Contact.Formal.Geometry
open W4Universal UniversalResidual HROriginalKMSixChartSurfaceRingDiagram HROriginalKMSixArcPairPrincipal
open HROriginalFirstVWireSide HROriginalFirstUWireSide
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMOriginalArcChartCompletedRings
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMOriginalCompletedChartPushoutOverWire
universe u
variable {K : Type u} [Field K] [CharZero K]
variable (c : K) (i : {z : K // z ^ 2 = -1})

local instance completedRosterNativeResidualRing (r : Fin 5) : CommRing (NativePivotAt c i r) :=
  Ideal.Quotient.commRing (nativePivotAtIdeal c i r)

def originalSixCompletedNativeRing : Option (Fin 5) → CommRingCat.{u}
  | none => CommRingCat.of (ActualSixthCompletedNativeRing c i)
  | some r => CommRingCat.of (NativePivotAt c i r)

def originalSixCompletedNativeOldLeg : (a : Option (Fin 5)) →
    originalSixChartRing K a ⟶ originalSixCompletedNativeRing c i a
  | none => CommRingCat.ofHom (originalSixthCompletedNativeRead c i)
  | some r => CommRingCat.ofHom (residualNative c i r)

def originalSixCompletedNativeBaseLeg : (a : Option (Fin 5)) →
    CommRingCat.of (Local.BaseRing c) ⟶ originalSixCompletedNativeRing c i a
  | none => CommRingCat.ofHom (originalSixthCompletedBase c i)
  | some r => CommRingCat.ofHom (originalFiveCompletedBase c i r)

def originalSixCompletedNativeRingIso : (a : Option (Fin 5)) →
    CommRingCat.of (secondCompletedArcTensor c (originalSixSurfaceWhole K a) i.1 i.2) ≅
      originalSixCompletedNativeRing c i a
  | none => originalSixthCompletedNativeIso c i
  | some r => originalFiveCompletedNativeIso c i r

theorem originalSixCompletedNativeRingIso_old (a : Option (Fin 5)) :
    CommRingCat.ofHom (originalChartReadIntoCompletion c (originalSixSurfaceWhole K a) i.1 i.2) ≫
      (originalSixCompletedNativeRingIso c i a).hom = originalSixCompletedNativeOldLeg c i a := by
  cases a with
  | none => exact originalSixthCompletedNativeIso_old c i
  | some r => exact originalFiveCompletedNativeIso_old c i r

theorem originalSixCompletedNativeRingIso_completed (a : Option (Fin 5)) :
    CommRingCat.ofHom (completedTargetToSecondArcTensor c (originalSixSurfaceWhole K a) i.1 i.2) ≫
      (originalSixCompletedNativeRingIso c i a).hom = originalSixCompletedNativeBaseLeg c i a := by
  cases a with
  | none => exact originalSixthCompletedNativeIso_completed c i
  | some r => exact originalFiveCompletedNativeIso_completed c i r

theorem originalSixCompletedNative_isPushout (a : Option (Fin 5)) :
    IsPushout (originalSixChartScalar K a) (CommRingCat.ofHom (wireToActualCompletedTarget c i.1 i.2))
      (originalSixCompletedNativeOldLeg c i a) (originalSixCompletedNativeBaseLeg c i a) := by
  cases a with
  | none => exact originalSixthCompleted_isPushout_overWire c i
  | some r => exact originalFiveCompleted_isPushout_overWire c i r

theorem originalSixCompletedNativeRingIso_marked_p (r : Fin 5) :
    (originalSixCompletedNativeRingIso c i (some r)).hom.hom
      (originalChartReadIntoCompletion c (originalSixSurfaceWhole K (some r)) i.1 i.2 (pAt K r)) =
        nativeAtP c i r :=
  originalFiveCompletedNativeIso_marked_p c i r

theorem originalSixCompletedNativeRingIso_marked_q (r : Fin 5) :
    (originalSixCompletedNativeRingIso c i (some r)).hom.hom
      (originalChartReadIntoCompletion c (originalSixSurfaceWhole K (some r)) i.1 i.2 (qAt K r)) =
        nativeAtQ c i r :=
  originalFiveCompletedNativeIso_marked_q c i r

theorem originalSixCompletedNativeRingIso_marked_Pu :
    (originalSixCompletedNativeRingIso c i none).hom.hom
      (originalChartReadIntoCompletion c (originalSixSurfaceWhole K none) i.1 i.2
        (oldUPrincipalRead K (oldUCoeff K (oldUPu K)))) =
      actualSixthCompletedPuRead c i (actualUCompletedPu c i) :=
  originalSixthCompletedNativeIso_Pu c i

#print axioms originalSixCompletedNativeRingIso_old
#print axioms originalSixCompletedNativeRingIso_completed
#print axioms originalSixCompletedNative_isPushout
#print axioms originalSixCompletedNativeRingIso_marked_p
#print axioms originalSixCompletedNativeRingIso_marked_q
#print axioms originalSixCompletedNativeRingIso_marked_Pu
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalSixCompletedNativeRingRoster
