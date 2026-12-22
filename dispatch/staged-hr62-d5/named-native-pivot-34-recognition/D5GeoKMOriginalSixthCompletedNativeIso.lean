import D5GeoKMOriginalSixthCompletedNativePushout
import HROriginalKMOriginalCompletedChartCanonicalIso

/-! The true two-step arc and completion tensor of the sixth original
chart is the native Pu localization of the completed reciprocal U
chart. It preserves the exact two structure maps and the original Pu. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalFirstUWireSide
open CategoryTheory CategoryTheory.Limits
open HigherReconstruction.D5Contact.Formal.Geometry
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalSecondChartOriginalSurface
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMOriginalArcChartCompletedRings
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMOriginalCompletedChartPushoutOverWire
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMOriginalCompletedChartCanonicalIso
universe u
variable {K : Type u} [Field K] [CharZero K]
variable (c : K) (i : {z : K // z ^ 2 = -1})

abbrev OriginalSixthSecondCompletedRing :=
  secondCompletedArcTensor c (originalSixthSurfaceScalar K) i.1 i.2

def originalSixthCompletedNativeIso :
    CommRingCat.of (OriginalSixthSecondCompletedRing c i) ≅ CommRingCat.of (ActualSixthCompletedNativeRing c i) :=
  originalCompletedChartCanonicalIso c (originalSixthSurfaceScalar K) i.1 i.2
    (originalSixthCompletedNativeRead c i) (originalSixthCompletedBase c i) (originalSixthCompleted_isPushout_overWire c i)

theorem originalSixthCompletedNativeIso_old :
    CommRingCat.ofHom (originalChartReadIntoCompletion c (originalSixthSurfaceScalar K) i.1 i.2) ≫
      (originalSixthCompletedNativeIso c i).hom = CommRingCat.ofHom (originalSixthCompletedNativeRead c i) :=
  originalCompletedChartCanonicalIso_old c (originalSixthSurfaceScalar K) i.1 i.2
    (originalSixthCompletedNativeRead c i) (originalSixthCompletedBase c i) (originalSixthCompleted_isPushout_overWire c i)

theorem originalSixthCompletedNativeIso_completed :
    CommRingCat.ofHom (completedTargetToSecondArcTensor c (originalSixthSurfaceScalar K) i.1 i.2) ≫
      (originalSixthCompletedNativeIso c i).hom = CommRingCat.ofHom (originalSixthCompletedBase c i) :=
  originalCompletedChartCanonicalIso_completed c (originalSixthSurfaceScalar K) i.1 i.2
    (originalSixthCompletedNativeRead c i) (originalSixthCompletedBase c i) (originalSixthCompleted_isPushout_overWire c i)

theorem originalSixthCompletedNativeIso_Pu :
    (originalSixthCompletedNativeIso c i).hom.hom
      (originalChartReadIntoCompletion c (originalSixthSurfaceScalar K) i.1 i.2
        (oldUPrincipalRead K (oldUCoeff K (oldUPu K)))) =
      actualSixthCompletedPuRead c i (actualUCompletedPu c i) := by
  have h : (originalSixthCompletedNativeIso c i).hom.hom
      (originalChartReadIntoCompletion c (originalSixthSurfaceScalar K) i.1 i.2
        (oldUPrincipalRead K (oldUCoeff K (oldUPu K)))) =
      originalSixthCompletedNativeRead c i (oldUPrincipalRead K (oldUCoeff K (oldUPu K))) :=
    congrArg (fun f : CommRingCat.of (OldUPrincipal K) ⟶ CommRingCat.of (ActualSixthCompletedNativeRing c i) =>
      f.hom (oldUPrincipalRead K (oldUCoeff K (oldUPu K)))) (originalSixthCompletedNativeIso_old c i)
  rw [h, originalSixthCompletedNativeRead_onOld, originalOldUCompletedRead_Pu]

#print axioms originalSixthCompletedNativeIso_old
#print axioms originalSixthCompletedNativeIso_completed
#print axioms originalSixthCompletedNativeIso_Pu
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalFirstUWireSide
