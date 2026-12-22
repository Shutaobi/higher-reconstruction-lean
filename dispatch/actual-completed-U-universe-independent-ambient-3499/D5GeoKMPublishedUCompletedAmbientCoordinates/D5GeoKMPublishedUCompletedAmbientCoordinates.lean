import D5GeoKMOriginalMvPolynomialPushoutUniverses
import HROriginalKMPublishedRawUProductClosedScalar
import D5GeoKMOriginalFirstUCompletedNativeWholePushout
import HROriginalKMOriginalCompletedChartCanonicalIso

/-! The literal smaller U-product ambient from the independently
constructed original graph has four native affine coordinates after
both actual base changes. No first or residual ratio is inverted. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedCompletedAmbientCoordinates
open CategoryTheory CategoryTheory.Limits
open HigherReconstruction.D5Contact.Formal.Geometry
open W4Universal UniversalResidual W4NativeSpecialization HROriginalFirstUWireSide HROriginalFirstVWireSide WireSideBaseChange
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMOriginalArcChartCompletedRings
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMOriginalCompletedChartPushoutOverWire
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMOriginalCompletedChartCanonicalIso
open HigherReconstruction.D5Contact.HROriginalMvPolynomialPushoutUniverses
universe u
variable {K : Type u} [Field K] [CharZero K]
variable (c : K) (i : {z : K // z ^ 2 = -1})

open HROriginalPublishedRawUProductClosedScalar

abbrev PublishedUCompletedAmbient := MvPolynomial (Fin 4) (ActualUCompletedChart c i)

def publishedUCompletedAmbientRead : OriginalWholeUNormalizedAmbient K →+* PublishedUCompletedAmbient c i :=
  MvPolynomial.map (originalOldUCompletedRead c i)

def publishedUCompletedAmbientBase : Local.BaseRing c →+* PublishedUCompletedAmbient c i :=
  MvPolynomial.C.comp (sideBase (KMOverlap.actual c i).rev)

theorem publishedUCompletedAmbient_isPushout :
    IsPushout (CommRingCat.ofHom (publishedRawUProductScalar K))
      (CommRingCat.ofHom (wireToActualCompletedTarget c i.1 i.2))
      (CommRingCat.ofHom (publishedUCompletedAmbientRead c i)) (CommRingCat.ofHom (publishedUCompletedAmbientBase c i)) :=
  originalPolynomialPushout (Fin 4) (originalOldUCompleted_isPushout c i)

def publishedUCompletedAmbientIso :
    CommRingCat.of (secondCompletedArcTensor c (publishedRawUProductScalar K) i.1 i.2) ≅ CommRingCat.of (PublishedUCompletedAmbient c i) :=
  originalCompletedChartCanonicalIso c (publishedRawUProductScalar K) i.1 i.2
    (publishedUCompletedAmbientRead c i) (publishedUCompletedAmbientBase c i) (publishedUCompletedAmbient_isPushout c i)

theorem publishedUCompletedAmbientIso_older :
    CommRingCat.ofHom (originalChartReadIntoCompletion c (publishedRawUProductScalar K) i.1 i.2) ≫
      (publishedUCompletedAmbientIso c i).hom = CommRingCat.ofHom (publishedUCompletedAmbientRead c i) :=
  originalCompletedChartCanonicalIso_old c (publishedRawUProductScalar K) i.1 i.2
    (publishedUCompletedAmbientRead c i) (publishedUCompletedAmbientBase c i) (publishedUCompletedAmbient_isPushout c i)

theorem publishedUCompletedAmbientIso_completed :
    CommRingCat.ofHom (completedTargetToSecondArcTensor c (publishedRawUProductScalar K) i.1 i.2) ≫
      (publishedUCompletedAmbientIso c i).hom = CommRingCat.ofHom (publishedUCompletedAmbientBase c i) :=
  originalCompletedChartCanonicalIso_completed c (publishedRawUProductScalar K) i.1 i.2
    (publishedUCompletedAmbientRead c i) (publishedUCompletedAmbientBase c i) (publishedUCompletedAmbient_isPushout c i)

theorem publishedUCompletedAmbientIso_slot (j : Fin 4) :
    (publishedUCompletedAmbientIso c i).hom.hom (originalChartReadIntoCompletion c (publishedRawUProductScalar K) i.1 i.2 (MvPolynomial.X j)) =
      MvPolynomial.X j := by
  have h := congrArg (fun a : CommRingCat.of (OriginalWholeUNormalizedAmbient K) ⟶ CommRingCat.of (PublishedUCompletedAmbient c i) =>
    a.hom (MvPolynomial.X j)) (publishedUCompletedAmbientIso_older c i)
  apply h.trans
  change MvPolynomial.map (originalOldUCompletedRead c i) (MvPolynomial.X j) = MvPolynomial.X j
  rw [MvPolynomial.map_X]

theorem publishedUCompletedAmbientIso_constant (a : OldUChart K) :
    (publishedUCompletedAmbientIso c i).hom.hom (originalChartReadIntoCompletion c (publishedRawUProductScalar K) i.1 i.2 (MvPolynomial.C a)) =
      MvPolynomial.C ((originalOldUCompletedRead c i) a) := by
  have h := congrArg (fun b : CommRingCat.of (OriginalWholeUNormalizedAmbient K) ⟶ CommRingCat.of (PublishedUCompletedAmbient c i) =>
    b.hom (MvPolynomial.C a)) (publishedUCompletedAmbientIso_older c i)
  apply h.trans
  change MvPolynomial.map (originalOldUCompletedRead c i) (MvPolynomial.C a) = MvPolynomial.C ((originalOldUCompletedRead c i) a)
  rw [MvPolynomial.map_C]

#print axioms publishedUCompletedAmbient_isPushout
#print axioms publishedUCompletedAmbientIso_completed
#print axioms publishedUCompletedAmbientIso_slot
#print axioms publishedUCompletedAmbientIso_constant
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedCompletedAmbientCoordinates
