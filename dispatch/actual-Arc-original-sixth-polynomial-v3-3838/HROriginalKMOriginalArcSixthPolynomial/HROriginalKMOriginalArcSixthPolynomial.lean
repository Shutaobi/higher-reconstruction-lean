import HROriginalKMOriginalArcChartCompare
import HROriginalKMOldSixthPuHPolynomial
import D5GeoKMNamedPrincipalLocalizationPushout

/-! The actual sixth first-arc chart is the displayed principal open
over the true disk K[[t]], with Pu·H specialized by the same family map.
This is the genuine free-polynomial and principal-localization base
change, followed by the same original affine-chart comparison. -/
open CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMSixthArcPolynomial
open GenericDoubleRoot Weyl Singular
open HROriginalSecondChartOriginalSurface HROriginalKMOriginalCartanBase HROriginalKMSixthPuHPolynomial
open HROriginalKMOriginalArcChartCompletedRings HROriginalKMOriginalWireArcScalarSquare
open HROriginalKMArcChartCompare HROriginalKMMarkedAffineProduct
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.NamedPrincipalBaseChange
universe u
variable (K : Type u) [Field K] (c : K)

abbrev OriginalSixthArcPolynomial := MvPolynomial Bool (Base K)

def originalSixthArcSpecialize : OriginalSixthPolynomial K →+* OriginalSixthArcPolynomial K :=
  MvPolynomial.map (parameter c)

def originalSixthArcPuH : OriginalSixthArcPolynomial K :=
  originalSixthArcSpecialize K c (oldSixthPuHDenominator K)

abbrev OriginalSixthArcPolynomialOpen := Localization.Away (originalSixthArcPuH K c)

local instance arcSixthExactLocalizationRing : CommRing (OriginalSixthArcPolynomialOpen K c) :=
  inferInstanceAs (CommRing (Localization.Away (originalSixthArcPuH K c)))

local instance arcSixthOldExactLocalizationRing : CommRing (OldSixthPuHPolynomialRing K) :=
  inferInstanceAs (CommRing (Localization.Away (oldSixthPuHDenominator K)))

def originalSixthArcDiskRead : Base K →+* OriginalSixthArcPolynomialOpen K c :=
  (algebraMap (OriginalSixthArcPolynomial K) (OriginalSixthArcPolynomialOpen K c)).comp MvPolynomial.C

def originalSixthArcOldRead : OldSixthPuHPolynomialRing K →+* OriginalSixthArcPolynomialOpen K c :=
  localizeAlong (originalSixthArcSpecialize K c) (oldSixthPuHDenominator K)

def originalSixthArcOldReadCat : CommRingCat.of (OldSixthPuHPolynomialRing K) ⟶
    CommRingCat.of (OriginalSixthArcPolynomialOpen K c) :=
  CommRingCat.ofHom (originalSixthArcOldRead K c)

theorem originalSixthArcPolynomial_isPushout :
    IsPushout (CommRingCat.ofHom (parameter c)) (CommRingCat.ofHom (oldSixthPuHBaseScalar K))
      (CommRingCat.ofHom (originalSixthArcDiskRead K c)) (originalSixthArcOldReadCat K c) := by
  have P : IsPushout (CommRingCat.ofHom (MvPolynomial.C : OriginalParameters K →+* OriginalSixthPolynomial K))
      (CommRingCat.ofHom (parameter c)) (CommRingCat.ofHom (originalSixthArcSpecialize K c))
      (CommRingCat.ofHom (MvPolynomial.C : Base K →+* OriginalSixthArcPolynomial K)) :=
    freePolynomial_baseChange_isPushout Bool (parameter c)
  have Q : IsPushout (principalBase (oldSixthPuHDenominator K))
      (CommRingCat.ofHom (originalSixthArcSpecialize K c))
      (originalSixthArcOldReadCat K c)
      (principalTarget (originalSixthArcSpecialize K c) (oldSixthPuHDenominator K)) :=
    principalLocalization_isPushout (originalSixthArcSpecialize K c) (oldSixthPuHDenominator K)
  have h := (P.paste_horiz Q).flip
  simpa only [principalBase, principalTarget, oldSixthPuHBaseScalar, originalSixthArcDiskRead,
    ← CommRingCat.ofHom_comp] using h

variable [CharZero K]

def originalArcSixthPolynomialEquiv :
    firstArcTensor c (originalSixthSurfaceScalar K) ≃+* OriginalSixthArcPolynomialOpen K c :=
  originalArcComparedRingEquiv c (originalSixthSurfaceScalar K) (oldSixthPuHBaseScalar K)
    (oldSixthPuHPolynomialEquiv K) (oldSixthPuHPolynomialEquiv_exact_Cartan K)
    (originalSixthArcDiskRead K c) (originalSixthArcOldRead K c) (originalSixthArcPolynomial_isPushout K c)

theorem originalArcSixthPolynomialEquiv_disk (t : Base K) :
    originalArcSixthPolynomialEquiv K c (diskToFirstArcTensor c (originalSixthSurfaceScalar K) t) =
      originalSixthArcDiskRead K c t :=
  originalArcComparedRingEquiv_disk c (originalSixthSurfaceScalar K) (oldSixthPuHBaseScalar K)
    (oldSixthPuHPolynomialEquiv K) (oldSixthPuHPolynomialEquiv_exact_Cartan K)
    (originalSixthArcDiskRead K c) (originalSixthArcOldRead K c) (originalSixthArcPolynomial_isPushout K c) t

theorem originalArcSixthPolynomialEquiv_old (z : OldUPrincipal K) :
    originalArcSixthPolynomialEquiv K c (chartToFirstArcTensor c (originalSixthSurfaceScalar K) z) =
      originalSixthArcOldRead K c (oldSixthPuHPolynomialEquiv K z) :=
  originalArcComparedRingEquiv_old c (originalSixthSurfaceScalar K) (oldSixthPuHBaseScalar K)
    (oldSixthPuHPolynomialEquiv K) (oldSixthPuHPolynomialEquiv_exact_Cartan K)
    (originalSixthArcDiskRead K c) (originalSixthArcOldRead K c) (originalSixthArcPolynomial_isPushout K c) z

#print axioms originalSixthArcPolynomial_isPushout
#print axioms originalArcSixthPolynomialEquiv
#print axioms originalArcSixthPolynomialEquiv_disk
#print axioms originalArcSixthPolynomialEquiv_old
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMSixthArcPolynomial
