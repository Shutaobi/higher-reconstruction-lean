import D5GeoKMPublishedRawUNativeProjectionFirst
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

def publishedOldUFirstCoeffMark : OldUChart K :=
  actualFirstUCutEquiv K (originalUSurface_ratio K)

abbrev PublishedOldUFirstCoeffOpen := Localization.Away (publishedOldUFirstCoeffMark K)

def publishedOldUFirstCoeffOpenRead : OldUChart K →+* PublishedOldUFirstCoeffOpen K :=
  algebraMap _ _

def publishedOldUFirstCoeffSurface : HROriginalWireBase.Surface K →+* PublishedOldUFirstCoeffOpen K :=
  (publishedOldUFirstCoeffOpenRead K).comp (originalOldUSurfaceArrow (K := K))

variable {K} (c : K) (i : {z : K // z ^ 2 = -1})

def publishedCompletedUFirstCoeffFromOld : PublishedOldUFirstCoeffOpen K →+* Overlap ((actual c i).rev) :=
  localizeToMatching (originalOldUCompletedRead c i) (publishedOldUFirstCoeffMark K) (coord ((actual c i).rev))
    (publishedUCompletedAmbient_old_first c i)

def publishedCompletedUFirstCoeffBase : Local.BaseRing c →+* Overlap ((actual c i).rev) :=
  (actualCompletedUNativeOverlapRead c i).comp (sideBase (actual c i).rev)

theorem publishedCompletedUFirstCoeffFromOld_read (a : OldUChart K) :
    publishedCompletedUFirstCoeffFromOld c i (publishedOldUFirstCoeffOpenRead K a) =
      actualCompletedUNativeOverlapRead c i (originalOldUCompletedRead c i a) :=
  localizeToMatching_read (originalOldUCompletedRead c i) (publishedOldUFirstCoeffMark K) (coord ((actual c i).rev))
    (publishedUCompletedAmbient_old_first c i) a

theorem publishedCompletedUFirstCoeffFromOld_mark :
    publishedCompletedUFirstCoeffFromOld c i (publishedOldUFirstCoeffOpenRead K (publishedOldUFirstCoeffMark K)) =
      gen ((actual c i).rev) :=
  (publishedCompletedUFirstCoeffFromOld_read c i (publishedOldUFirstCoeffMark K)).trans
    (congrArg (actualCompletedUNativeOverlapRead c i) (publishedUCompletedAmbient_old_first c i))

omit [CharZero K] in
theorem publishedCompletedUFirstCoeffBase_read (a : Local.BaseRing c) :
    publishedCompletedUFirstCoeffBase c i a = coeff ((actual c i).rev) a := rfl

theorem publishedCompletedUFirstCoeff_isPushout :
    IsPushout (CommRingCat.ofHom (publishedOldUFirstCoeffOpenRead K))
      (CommRingCat.ofHom (originalOldUCompletedRead c i))
      (CommRingCat.ofHom (publishedCompletedUFirstCoeffFromOld c i))
      (CommRingCat.ofHom (actualCompletedUNativeOverlapRead c i)) :=
  localizeToMatching_isPushout (originalOldUCompletedRead c i) (publishedOldUFirstCoeffMark K) (coord ((actual c i).rev))
    (publishedUCompletedAmbient_old_first c i)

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
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedCompletedAmbientCoordinates
