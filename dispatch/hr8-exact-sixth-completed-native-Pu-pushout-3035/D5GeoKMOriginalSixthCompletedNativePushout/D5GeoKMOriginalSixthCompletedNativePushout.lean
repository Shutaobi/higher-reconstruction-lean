import D5GeoKMOriginalFirstUCompletedNativeWholePushout
import D5GeoKMNamedPrincipalLocalizationMatching
import HROriginalKMSecondChartOriginalSurface

/-! The native completed sixth chart is the exact Pu localization of
Chart(actual.rev). Its pushout over the original wire is obtained by
pasting the whole reciprocal chart pushout and the Pu square. V is
never inverted and no graph closure is recomputed. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalFirstUWireSide
open CategoryTheory CategoryTheory.Limits
open HROriginalWireBase WireSideBaseChange NamedPrincipalBaseChange
open HigherReconstruction.D5Contact.Formal.Geometry
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMOriginalCompletedChartPushoutOverWire
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalSecondChartOriginalSurface
universe u
variable {K : Type u} [Field K] [CharZero K]
variable (c : K) (i : {z : K // z ^ 2 = -1})

local instance completedSixthParentRing : CommRing (ActualUCompletedChart c i) :=
  Ideal.Quotient.commRing (KMOverlap.relations (KMOverlap.actual c i).rev)

abbrev ActualSixthCompletedNativeRing := Localization.Away (actualUCompletedPu c i)

def actualSixthCompletedPuRead : ActualUCompletedChart c i →+* ActualSixthCompletedNativeRing c i :=
  algebraMap _ _

def originalSixthCompletedNativeRead : OldUPrincipal K →+* ActualSixthCompletedNativeRing c i :=
  localizeToMatching (originalOldUCompletedRead c i) (oldUCoeff K (oldUPu K))
    (actualUCompletedPu c i) (originalOldUCompletedRead_Pu c i)

def originalSixthCompletedBase : Local.BaseRing c →+* ActualSixthCompletedNativeRing c i :=
  (actualSixthCompletedPuRead c i).comp (sideBase (KMOverlap.actual c i).rev)

theorem originalSixthCompletedNativeRead_onOld (a : OldUChart K) :
    originalSixthCompletedNativeRead c i (oldUPrincipalRead K a) =
      actualSixthCompletedPuRead c i (originalOldUCompletedRead c i a) :=
  localizeToMatching_read (originalOldUCompletedRead c i) (oldUCoeff K (oldUPu K))
    (actualUCompletedPu c i) (originalOldUCompletedRead_Pu c i) a

theorem originalSixthCompletedPu_isPushout :
    IsPushout (CommRingCat.ofHom (oldUPrincipalRead K)) (CommRingCat.ofHom (originalOldUCompletedRead c i))
      (CommRingCat.ofHom (originalSixthCompletedNativeRead c i)) (CommRingCat.ofHom (actualSixthCompletedPuRead c i)) :=
  localizeToMatching_isPushout (originalOldUCompletedRead c i) (oldUCoeff K (oldUPu K))
    (actualUCompletedPu c i) (originalOldUCompletedRead_Pu c i)

theorem originalSixthCompleted_isPushout_overWire :
    IsPushout (CommRingCat.ofHom (originalSixthSurfaceScalar K))
      (CommRingCat.ofHom (wireToActualCompletedTarget c i.1 i.2))
      (CommRingCat.ofHom (originalSixthCompletedNativeRead c i))
      (CommRingCat.ofHom (originalSixthCompletedBase c i)) :=
  (originalOldUCompleted_isPushout c i).paste_horiz (originalSixthCompletedPu_isPushout c i)

#print axioms originalSixthCompletedNativeRead_onOld
#print axioms originalSixthCompletedPu_isPushout
#print axioms originalSixthCompleted_isPushout_overWire
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalFirstUWireSide
