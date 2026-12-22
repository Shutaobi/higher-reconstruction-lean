import D5GeoKMPublishedRawVNativeProjectionFirst
import D5GeoKMOriginalCompletedNativeMixedPuPvMarks
import D5GeoKMNamedPrincipalLocalizationMatching

/-! The genuine first-ratio common chart of the original coefficient
side is the completed base change of the literal old principal open.
The scalar maps are those of the actual original wire and complete
base, not auxiliary presentations. No Pₐ is inverted. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedCompletedAmbientCoordinates
open CategoryTheory CategoryTheory.Limits
open HigherReconstruction.D5Contact.Formal.Geometry
open W4Universal UniversalResidual W4NativeSpecialization
open HROriginalFirstUWireSide HROriginalFirstVWireSide WireSideBaseChange HROriginalWireBase
open NamedPrincipalBaseChange
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMOriginalCompletedChartPushoutOverWire

universe u
variable (K : Type u) [Field K] [CharZero K]

def publishedOldVFirstCoeffMark : OldVChart K :=
  actualFirstVCutEquiv K (originalVSurface_ratio K)

abbrev PublishedOldVFirstCoeffOpen := Localization.Away (publishedOldVFirstCoeffMark K)

def publishedOldVFirstCoeffOpenRead : OldVChart K →+* PublishedOldVFirstCoeffOpen K :=
  algebraMap _ _

def publishedOldVFirstCoeffSurface : HROriginalWireBase.Surface K →+* PublishedOldVFirstCoeffOpen K :=
  (publishedOldVFirstCoeffOpenRead K).comp (originalOldVSurfaceArrow (K := K))

variable {K} (c : K) (i : {z : K // z ^ 2 = -1})

def publishedCompletedVFirstCoeffFromOld : PublishedOldVFirstCoeffOpen K →+* Overlap (actual c i) :=
  localizeToMatching (w4OldNative c i) (publishedOldVFirstCoeffMark K) (coord (actual c i))
    (publishedVCompletedAmbient_old_first c i)

def publishedCompletedVFirstCoeffBase : Local.BaseRing c →+* Overlap (actual c i) :=
  (actualCompletedVNativeOverlapRead c i).comp (vChartScalar c i)

theorem publishedCompletedVFirstCoeffFromOld_read (a : OldVChart K) :
    publishedCompletedVFirstCoeffFromOld c i (publishedOldVFirstCoeffOpenRead K a) =
      actualCompletedVNativeOverlapRead c i (w4OldNative c i a) :=
  localizeToMatching_read (w4OldNative c i) (publishedOldVFirstCoeffMark K) (coord (actual c i))
    (publishedVCompletedAmbient_old_first c i) a

theorem publishedCompletedVFirstCoeffFromOld_mark :
    publishedCompletedVFirstCoeffFromOld c i (publishedOldVFirstCoeffOpenRead K (publishedOldVFirstCoeffMark K)) =
      gen (actual c i) :=
  (publishedCompletedVFirstCoeffFromOld_read c i (publishedOldVFirstCoeffMark K)).trans
    (congrArg (actualCompletedVNativeOverlapRead c i) (publishedVCompletedAmbient_old_first c i))

omit [CharZero K] in
theorem publishedCompletedVFirstCoeffBase_read (a : Local.BaseRing c) :
    publishedCompletedVFirstCoeffBase c i a = coeff (actual c i) a := rfl

theorem publishedCompletedVFirstCoeff_isPushout :
    IsPushout (CommRingCat.ofHom (publishedOldVFirstCoeffOpenRead K))
      (CommRingCat.ofHom (w4OldNative c i))
      (CommRingCat.ofHom (publishedCompletedVFirstCoeffFromOld c i))
      (CommRingCat.ofHom (actualCompletedVNativeOverlapRead c i)) :=
  localizeToMatching_isPushout (w4OldNative c i) (publishedOldVFirstCoeffMark K) (coord (actual c i))
    (publishedVCompletedAmbient_old_first c i)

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
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedCompletedAmbientCoordinates
