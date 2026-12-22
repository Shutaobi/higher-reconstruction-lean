import D5ActualOriginalWireZeroCartanPushout
import HROriginalKMOldSixthPuHPolynomial
import HROriginalKMNativeFreePolynomialBaseChange
import D5GeoKMNamedPrincipalLocalizationPushout

/-! The literal original sixth chart at the Cartan origin is the
principal localization of the two-variable polynomial ring at the
actual specialization of the old Pu*H denominator. This is base
change over B, not a fibre over a selected point of the Wire. -/
open CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth

open HROriginalKMSixthPuHPolynomial HROriginalKMOriginalCartanBase
open HROriginalKMMarkedAffineProduct
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.NamedPrincipalBaseChange
universe u
variable (K : Type u) [Field K]

def originalOldSixthZeroCartanSpecialize : OriginalSixthPolynomial K →+* MvPolynomial Bool K :=
  MvPolynomial.map (originalCartanOrigin K)

abbrev OriginalOldSixthZeroCartanPolynomialOpen :=
  Localization.Away (originalOldSixthZeroCartanSpecialize K (oldSixthPuHDenominator K))

local instance originalOldSixthPolyOpenRing : CommRing (OldSixthPuHPolynomialRing K) :=
  inferInstanceAs (CommRing (Localization.Away (oldSixthPuHDenominator K)))

def originalOldSixthZeroCartanPolynomialRead :
    OldSixthPuHPolynomialRing K →+* OriginalOldSixthZeroCartanPolynomialOpen K :=
  localizeAlong (originalOldSixthZeroCartanSpecialize K) (oldSixthPuHDenominator K)

def originalOldSixthZeroCartanPolynomialScalar : K →+* OriginalOldSixthZeroCartanPolynomialOpen K :=
  (algebraMap (MvPolynomial Bool K) (OriginalOldSixthZeroCartanPolynomialOpen K)).comp MvPolynomial.C

theorem originalOldSixthZeroCartanPolynomialOpen_isPushout :
    IsPushout (CommRingCat.ofHom (originalCartanOrigin K))
      (CommRingCat.ofHom (oldSixthPuHBaseScalar K))
      (CommRingCat.ofHom (originalOldSixthZeroCartanPolynomialScalar K))
      (CommRingCat.ofHom (originalOldSixthZeroCartanPolynomialRead K)) := by
  have P : IsPushout (CommRingCat.ofHom (MvPolynomial.C : OriginalParameters K →+* OriginalSixthPolynomial K))
      (CommRingCat.ofHom (originalCartanOrigin K))
      (CommRingCat.ofHom (originalOldSixthZeroCartanSpecialize K))
      (CommRingCat.ofHom (MvPolynomial.C : K →+* MvPolynomial Bool K)) :=
    freePolynomial_baseChange_isPushout Bool (originalCartanOrigin K)
  have Q : IsPushout (principalBase (oldSixthPuHDenominator K))
      (CommRingCat.ofHom (originalOldSixthZeroCartanSpecialize K))
      (CommRingCat.ofHom (originalOldSixthZeroCartanPolynomialRead K))
      (principalTarget (originalOldSixthZeroCartanSpecialize K) (oldSixthPuHDenominator K)) :=
    principalLocalization_isPushout (originalOldSixthZeroCartanSpecialize K) (oldSixthPuHDenominator K)
  have h := (P.paste_horiz Q).flip
  simpa only [principalBase, principalTarget, oldSixthPuHBaseScalar,
    originalOldSixthZeroCartanPolynomialScalar, ← CommRingCat.ofHom_comp] using h

#print axioms originalOldSixthZeroCartanPolynomialOpen_isPushout
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
