import HROriginalKMOriginalCompletedChartPushoutOverWire
import HROriginalKMSixArcPairPrincipal
import D5GeoKMNamedNativePivot34ChartPushouts

/-! Apply the independent marked native pivot presentations to the
literal completed old V coefficient square. This keeps the only
pending old-V identification explicit as a local lemma input, which
the independent old V proof must discharge for the terminal result. -/

open CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMNamedA34CompletedChartPresentations

open GenericDoubleRoot Weyl Singular
open W4Universal UniversalResidual W4NativeSpecialization OriginalRatioAmbient
open HROriginalWireBase HROriginalFirstWire HROriginalKMSixArcPairPrincipal
open HROriginalKMOriginalCompletedChartPushoutOverWire
universe u
variable (K : Type u) [Field K]

def a34OldVSurfaceRead : HROriginalWireBase.Surface K →+* OldVChart K :=
  (actualFirstVCutEquiv K).toRingHom.comp (vRead K)

variable {K} [CharZero K]
variable (c : K) (i : {z : K // z ^ 2 = -1})

/-- The actual old V presentation must prove this square, with both fixed reads. -/
abbrev A34OldVCompletedPushout : Prop :=
  IsPushout (CommRingCat.ofHom (a34OldVSurfaceRead K))
    (CommRingCat.ofHom (wireToActualCompletedTarget c i.1 i.2))
    (CommRingCat.ofHom (w4OldNative c i)) (CommRingCat.ofHom (vChartScalar c i))

local instance namedCompletedA34ThirdRing : CommRing (ThirdPivot c i) :=
  Ideal.Quotient.commRing (thirdPivotIdeal c i)
local instance namedCompletedA34FourthRing : CommRing (FourthPivot c i) :=
  Ideal.Quotient.commRing (fourthPivotIdeal c i)

def namedA34ThirdCompletedScalar : Local.BaseRing c →+* ThirdPivot c i :=
  (thirdPivotScalar c i).comp (vChartScalar c i)

def namedA34FourthCompletedScalar : Local.BaseRing c →+* FourthPivot c i :=
  (fourthPivotScalar c i).comp (vChartScalar c i)

theorem namedA34ThirdChart_completed_pushout (hV : A34OldVCompletedPushout c i) :
    IsPushout (CommRingCat.ofHom (originalSixSurfaceWhole K (some (2 : Fin 5))))
      (CommRingCat.ofHom (wireToActualCompletedTarget c i.1 i.2))
      (CommRingCat.ofHom (namedA34ChartThirdRead c i)) (CommRingCat.ofHom (namedA34ThirdCompletedScalar c i)) := by
  have h := hV.paste_horiz (namedA34ChartThird_isPushout c i)
  simpa only [namedA34ThirdCompletedScalar, ← CommRingCat.ofHom_comp] using h

theorem namedA34FourthChart_completed_pushout (hV : A34OldVCompletedPushout c i) :
    IsPushout (CommRingCat.ofHom (originalSixSurfaceWhole K (some (3 : Fin 5))))
      (CommRingCat.ofHom (wireToActualCompletedTarget c i.1 i.2))
      (CommRingCat.ofHom (namedA34ChartFourthRead c i)) (CommRingCat.ofHom (namedA34FourthCompletedScalar c i)) := by
  have h := hV.paste_horiz (namedA34ChartFourth_isPushout c i)
  simpa only [namedA34FourthCompletedScalar, ← CommRingCat.ofHom_comp] using h

#print axioms namedA34ThirdChart_completed_pushout
#print axioms namedA34FourthChart_completed_pushout

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMNamedA34CompletedChartPresentations
