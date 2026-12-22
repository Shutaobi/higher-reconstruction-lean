import D5GeoKMOriginalFirstVCompletedW4Pushout
import D5GeoKMUniversalResidualNativeCategoricalPushout
import HROriginalKMSecondChartOriginalSurface

/-! The actual whole completed chart pushout for every one of the
five original ordered residual pivots. Pasting uses the same old V
base and its independently checked w4OldNative equality. The sixth
chart is deliberately not part of this five-branch declaration. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalFirstVWireSide
open CategoryTheory CategoryTheory.Limits
open HigherReconstruction.D5Contact.Formal.Geometry
open W4Universal UniversalResidual W4NativeSpecialization
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalSecondChartOriginalSurface
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMOriginalCompletedChartPushoutOverWire
universe u
variable {K : Type u} [Field K] [CharZero K]
variable (c : K) (i : {z : K // z ^ 2 = -1}) (r : Fin 5)

local instance originalCompletedFivePivotRing : CommRing (NativePivotAt c i r) :=
  Ideal.Quotient.commRing (nativePivotAtIdeal c i r)

def originalFiveCompletedBase : Local.BaseRing c →+* NativePivotAt c i r :=
  (nativeAtCoeff c i r).comp (KMOverlap.vChartScalar c i)

theorem originalFiveCompleted_isPushout_overWire :
    IsPushout (CommRingCat.ofHom (originalPivotSurfaceScalar K r))
      (CommRingCat.ofHom (wireToActualCompletedTarget c i.1 i.2))
      (CommRingCat.ofHom (residualNative c i r))
      (CommRingCat.ofHom (originalFiveCompletedBase c i r)) :=
  (originalOldV_w4Native_isPushout c i).paste_horiz (nativeAtIsPushoutCommRingCat c i r)

theorem originalFiveCompleted_reads_wire (a : HROriginalWireBase.Surface K) :
    residualNative c i r (originalPivotSurfaceScalar K r a) =
      originalFiveCompletedBase c i r (wireToActualCompletedTarget c i.1 i.2 a) :=
  congrArg (fun h : CommRingCat.of (HROriginalWireBase.Surface K) ⟶
    CommRingCat.of (NativePivotAt c i r) => h.hom a) (originalFiveCompleted_isPushout_overWire c i r).w

#print axioms originalFiveCompleted_isPushout_overWire
#print axioms originalFiveCompleted_reads_wire
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalFirstVWireSide
