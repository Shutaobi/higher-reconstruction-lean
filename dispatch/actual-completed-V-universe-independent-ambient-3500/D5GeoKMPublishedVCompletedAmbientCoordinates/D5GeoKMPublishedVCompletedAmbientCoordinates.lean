import D5GeoKMOriginalMvPolynomialPushoutUniverses
import HROriginalKMPublishedRawVProductClosedScalar
import D5GeoKMOriginalFirstVCompletedW4Pushout
import HROriginalKMOriginalCompletedChartCanonicalIso

/-! The literal smaller V-product ambient from the independently
constructed original graph has four native affine coordinates after
both actual base changes. No first or residual ratio is inverted. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedCompletedAmbientCoordinates
open CategoryTheory CategoryTheory.Limits
open HigherReconstruction.D5Contact.Formal.Geometry
open W4Universal UniversalResidual W4NativeSpecialization HROriginalFirstVWireSide
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMOriginalArcChartCompletedRings
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMOriginalCompletedChartPushoutOverWire
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMOriginalCompletedChartCanonicalIso
open HigherReconstruction.D5Contact.HROriginalMvPolynomialPushoutUniverses
universe u
variable {K : Type u} [Field K] [CharZero K]
variable (c : K) (i : {z : K // z ^ 2 = -1})

open HROriginalPublishedRawVProductClosedScalar

abbrev PublishedVCompletedAmbient := MvPolynomial (Fin 4) (KMOverlap.VChart c i)

def publishedVCompletedAmbientRead : ResidualAmbient K →+* PublishedVCompletedAmbient c i :=
  MvPolynomial.map (w4OldNative c i)

def publishedVCompletedAmbientBase : Local.BaseRing c →+* PublishedVCompletedAmbient c i :=
  MvPolynomial.C.comp (vChartScalar c i)

theorem publishedVCompletedAmbient_isPushout :
    IsPushout (CommRingCat.ofHom (publishedRawVProductScalar K))
      (CommRingCat.ofHom (wireToActualCompletedTarget c i.1 i.2))
      (CommRingCat.ofHom (publishedVCompletedAmbientRead c i)) (CommRingCat.ofHom (publishedVCompletedAmbientBase c i)) :=
  originalPolynomialPushout (Fin 4) (originalOldV_w4Native_isPushout c i)

def publishedVCompletedAmbientIso :
    CommRingCat.of (secondCompletedArcTensor c (publishedRawVProductScalar K) i.1 i.2) ≅ CommRingCat.of (PublishedVCompletedAmbient c i) :=
  originalCompletedChartCanonicalIso c (publishedRawVProductScalar K) i.1 i.2
    (publishedVCompletedAmbientRead c i) (publishedVCompletedAmbientBase c i) (publishedVCompletedAmbient_isPushout c i)

theorem publishedVCompletedAmbientIso_older :
    CommRingCat.ofHom (originalChartReadIntoCompletion c (publishedRawVProductScalar K) i.1 i.2) ≫
      (publishedVCompletedAmbientIso c i).hom = CommRingCat.ofHom (publishedVCompletedAmbientRead c i) :=
  originalCompletedChartCanonicalIso_old c (publishedRawVProductScalar K) i.1 i.2
    (publishedVCompletedAmbientRead c i) (publishedVCompletedAmbientBase c i) (publishedVCompletedAmbient_isPushout c i)

theorem publishedVCompletedAmbientIso_completed :
    CommRingCat.ofHom (completedTargetToSecondArcTensor c (publishedRawVProductScalar K) i.1 i.2) ≫
      (publishedVCompletedAmbientIso c i).hom = CommRingCat.ofHom (publishedVCompletedAmbientBase c i) :=
  originalCompletedChartCanonicalIso_completed c (publishedRawVProductScalar K) i.1 i.2
    (publishedVCompletedAmbientRead c i) (publishedVCompletedAmbientBase c i) (publishedVCompletedAmbient_isPushout c i)

theorem publishedVCompletedAmbientIso_slot (j : Fin 4) :
    (publishedVCompletedAmbientIso c i).hom.hom (originalChartReadIntoCompletion c (publishedRawVProductScalar K) i.1 i.2 (MvPolynomial.X j)) =
      MvPolynomial.X j := by
  have h := congrArg (fun a : CommRingCat.of (ResidualAmbient K) ⟶ CommRingCat.of (PublishedVCompletedAmbient c i) =>
    a.hom (MvPolynomial.X j)) (publishedVCompletedAmbientIso_older c i)
  apply h.trans
  change MvPolynomial.map (w4OldNative c i) (MvPolynomial.X j) = MvPolynomial.X j
  rw [MvPolynomial.map_X]

theorem publishedVCompletedAmbientIso_constant (a : OldVChart K) :
    (publishedVCompletedAmbientIso c i).hom.hom (originalChartReadIntoCompletion c (publishedRawVProductScalar K) i.1 i.2 (MvPolynomial.C a)) =
      MvPolynomial.C ((w4OldNative c i) a) := by
  have h := congrArg (fun b : CommRingCat.of (ResidualAmbient K) ⟶ CommRingCat.of (PublishedVCompletedAmbient c i) =>
    b.hom (MvPolynomial.C a)) (publishedVCompletedAmbientIso_older c i)
  apply h.trans
  change MvPolynomial.map (w4OldNative c i) (MvPolynomial.C a) = MvPolynomial.C ((w4OldNative c i) a)
  rw [MvPolynomial.map_C]

#print axioms publishedVCompletedAmbient_isPushout
#print axioms publishedVCompletedAmbientIso_completed
#print axioms publishedVCompletedAmbientIso_slot
#print axioms publishedVCompletedAmbientIso_constant
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedCompletedAmbientCoordinates
