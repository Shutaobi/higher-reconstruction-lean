import D5GeoKMOriginalFirstUCompletedNativeWholePushout
import D5GeoKMOriginalFirstVCompletedW4Pushout
import D5GeoKMOriginalCompletedNativeMixedPuPvMarks
import D5GeoKMNamedPrincipalLocalizationMatching

/-! A joint pure coefficient presentation of the actual first common
charts over the same original wire.  Each old marked side and each
completed open are unchanged.  This imports neither of the completed
residual graph coefficient presentation modules; their independently
named local instances must not be imported together here. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedCompletedFirstCommon
open CategoryTheory CategoryTheory.Limits
open HigherReconstruction.D5Contact.Formal.Geometry
open W4Universal UniversalResidual W4NativeSpecialization
open HROriginalFirstUWireSide HROriginalFirstVWireSide WireSideBaseChange HROriginalWireBase
open NamedPrincipalBaseChange
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMOriginalCompletedChartPushoutOverWire

universe u

section FirstU
variable (K : Type u) [Field K] [CharZero K]

def publishedOldUFirstCoeffMark : OldUChart K :=
  actualFirstUCutEquiv K (originalUSurface_ratio K)

abbrev PublishedOldUFirstCoeffOpen := Localization.Away (publishedOldUFirstCoeffMark K)

def publishedOldUFirstCoeffOpenRead : OldUChart K →+* PublishedOldUFirstCoeffOpen K :=
  algebraMap _ _

def publishedOldUFirstCoeffSurface : HROriginalWireBase.Surface K →+* PublishedOldUFirstCoeffOpen K :=
  (publishedOldUFirstCoeffOpenRead K).comp (originalOldUSurfaceArrow (K := K))

variable {K} (c : K) (i : {z : K // z ^ 2 = -1})

private theorem publishedCompletedUFirstOldMark_read :
    originalOldUCompletedRead c i (actualFirstUCutEquiv K (originalUSurface_ratio K)) =
      coord (actual c i).rev := by
  change originalUCompletedFromSide c i
      (originalUWirePresentation K ((actualFirstUCutEquiv K).symm
        (actualFirstUCutEquiv K (originalUSurface_ratio K)))) = _
  rw [RingEquiv.symm_apply_apply, originalUWirePresentation_ratio, originalUCompletedFromSide_X]

def publishedCompletedUFirstCoeffFromOld : PublishedOldUFirstCoeffOpen K →+* Overlap ((actual c i).rev) :=
  localizeToMatching (originalOldUCompletedRead c i) (publishedOldUFirstCoeffMark K) (coord ((actual c i).rev))
    (publishedCompletedUFirstOldMark_read c i)

def publishedCompletedUFirstCoeffBase : Local.BaseRing c →+* Overlap ((actual c i).rev) :=
  (actualCompletedUNativeOverlapRead c i).comp (sideBase (actual c i).rev)

theorem publishedCompletedUFirstCoeffFromOld_read (a : OldUChart K) :
    publishedCompletedUFirstCoeffFromOld c i (publishedOldUFirstCoeffOpenRead K a) =
      actualCompletedUNativeOverlapRead c i (originalOldUCompletedRead c i a) :=
  localizeToMatching_read (originalOldUCompletedRead c i) (publishedOldUFirstCoeffMark K) (coord ((actual c i).rev))
    (publishedCompletedUFirstOldMark_read c i) a

theorem publishedCompletedUFirstCoeffFromOld_mark :
    publishedCompletedUFirstCoeffFromOld c i (publishedOldUFirstCoeffOpenRead K (publishedOldUFirstCoeffMark K)) =
      gen ((actual c i).rev) :=
  (publishedCompletedUFirstCoeffFromOld_read c i (publishedOldUFirstCoeffMark K)).trans
    (congrArg (actualCompletedUNativeOverlapRead c i) (publishedCompletedUFirstOldMark_read c i))

omit [CharZero K] in
theorem publishedCompletedUFirstCoeffBase_read (a : Local.BaseRing c) :
    publishedCompletedUFirstCoeffBase c i a = coeff ((actual c i).rev) a := rfl

theorem publishedCompletedUFirstCoeff_isPushout :
    IsPushout (CommRingCat.ofHom (publishedOldUFirstCoeffOpenRead K))
      (CommRingCat.ofHom (originalOldUCompletedRead c i))
      (CommRingCat.ofHom (publishedCompletedUFirstCoeffFromOld c i))
      (CommRingCat.ofHom (actualCompletedUNativeOverlapRead c i)) :=
  localizeToMatching_isPushout (originalOldUCompletedRead c i) (publishedOldUFirstCoeffMark K) (coord ((actual c i).rev))
    (publishedCompletedUFirstOldMark_read c i)

theorem publishedCompletedUFirstCoeff_isPushout_overWire :
    IsPushout (CommRingCat.ofHom (publishedOldUFirstCoeffSurface K))
      (CommRingCat.ofHom (wireToActualCompletedTarget c i.1 i.2))
      (CommRingCat.ofHom (publishedCompletedUFirstCoeffFromOld c i))
      (CommRingCat.ofHom (publishedCompletedUFirstCoeffBase c i)) :=
  (originalOldUCompleted_isPushout c i).paste_horiz (publishedCompletedUFirstCoeff_isPushout c i)

#print axioms publishedCompletedUFirstCoeffFromOld_read
#print axioms publishedCompletedUFirstCoeffFromOld_mark
#print axioms publishedCompletedUFirstCoeffBase_read
#print axioms publishedCompletedUFirstCoeff_isPushout_overWire
end FirstU

section FirstV
variable (K : Type u) [Field K] [CharZero K]

def publishedOldVFirstCoeffMark : OldVChart K :=
  actualFirstVCutEquiv K (originalVSurface_ratio K)

abbrev PublishedOldVFirstCoeffOpen := Localization.Away (publishedOldVFirstCoeffMark K)

def publishedOldVFirstCoeffOpenRead : OldVChart K →+* PublishedOldVFirstCoeffOpen K :=
  algebraMap _ _

def publishedOldVFirstCoeffSurface : HROriginalWireBase.Surface K →+* PublishedOldVFirstCoeffOpen K :=
  (publishedOldVFirstCoeffOpenRead K).comp (originalOldVSurfaceArrow (K := K))

variable {K} (c : K) (i : {z : K // z ^ 2 = -1})

private theorem publishedCompletedVFirstOldMark_read :
    w4OldNative c i (actualFirstVCutEquiv K (originalVSurface_ratio K)) =
      coord (actual c i) := by
  rw [← originalOldVNativeCompletedRead_eq_w4OldNative c i]
  exact originalOldVNativeCompletedRead_cutRatio c i

def publishedCompletedVFirstCoeffFromOld : PublishedOldVFirstCoeffOpen K →+* Overlap (actual c i) :=
  localizeToMatching (w4OldNative c i) (publishedOldVFirstCoeffMark K) (coord (actual c i))
    (publishedCompletedVFirstOldMark_read c i)

def publishedCompletedVFirstCoeffBase : Local.BaseRing c →+* Overlap (actual c i) :=
  (actualCompletedVNativeOverlapRead c i).comp (vChartScalar c i)

theorem publishedCompletedVFirstCoeffFromOld_read (a : OldVChart K) :
    publishedCompletedVFirstCoeffFromOld c i (publishedOldVFirstCoeffOpenRead K a) =
      actualCompletedVNativeOverlapRead c i (w4OldNative c i a) :=
  localizeToMatching_read (w4OldNative c i) (publishedOldVFirstCoeffMark K) (coord (actual c i))
    (publishedCompletedVFirstOldMark_read c i) a

theorem publishedCompletedVFirstCoeffFromOld_mark :
    publishedCompletedVFirstCoeffFromOld c i (publishedOldVFirstCoeffOpenRead K (publishedOldVFirstCoeffMark K)) =
      gen (actual c i) :=
  (publishedCompletedVFirstCoeffFromOld_read c i (publishedOldVFirstCoeffMark K)).trans
    (congrArg (actualCompletedVNativeOverlapRead c i) (publishedCompletedVFirstOldMark_read c i))

omit [CharZero K] in
theorem publishedCompletedVFirstCoeffBase_read (a : Local.BaseRing c) :
    publishedCompletedVFirstCoeffBase c i a = coeff (actual c i) a := rfl

theorem publishedCompletedVFirstCoeff_isPushout :
    IsPushout (CommRingCat.ofHom (publishedOldVFirstCoeffOpenRead K))
      (CommRingCat.ofHom (w4OldNative c i))
      (CommRingCat.ofHom (publishedCompletedVFirstCoeffFromOld c i))
      (CommRingCat.ofHom (actualCompletedVNativeOverlapRead c i)) :=
  localizeToMatching_isPushout (w4OldNative c i) (publishedOldVFirstCoeffMark K) (coord (actual c i))
    (publishedCompletedVFirstOldMark_read c i)

theorem publishedCompletedVFirstCoeff_isPushout_overWire :
    IsPushout (CommRingCat.ofHom (publishedOldVFirstCoeffSurface K))
      (CommRingCat.ofHom (wireToActualCompletedTarget c i.1 i.2))
      (CommRingCat.ofHom (publishedCompletedVFirstCoeffFromOld c i))
      (CommRingCat.ofHom (publishedCompletedVFirstCoeffBase c i)) :=
  (originalOldV_w4Native_isPushout c i).paste_horiz (publishedCompletedVFirstCoeff_isPushout c i)

#print axioms publishedCompletedVFirstCoeffFromOld_read
#print axioms publishedCompletedVFirstCoeffFromOld_mark
#print axioms publishedCompletedVFirstCoeffBase_read
#print axioms publishedCompletedVFirstCoeff_isPushout_overWire
end FirstV

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedCompletedFirstCommon
