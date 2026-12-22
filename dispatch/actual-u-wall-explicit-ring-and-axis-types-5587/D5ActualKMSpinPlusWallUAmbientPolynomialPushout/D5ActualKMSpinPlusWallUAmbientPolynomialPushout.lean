import D5ActualKMSpinPlusWallParameter
import HROriginalKMOldSixthPuHPolynomial
import D5GeoKMNamedPrincipalLocalizationPushout
import HROriginalKMNativeFreePolynomialBaseChange

/-! The original U sixth affine chart after the fifth actual wall
is the polynomial plane localized at the literal P_u H base
change. Keep this denominator until the later Z=-b₃² cut. -/
open CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMSixthPuHPolynomial HROriginalKMOriginalCartanBase HROriginalKMMarkedAffineProduct
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.NamedPrincipalBaseChange
universe u
variable (K : Type u) [Field K]

abbrev ActualKMSpinPlusWallUPlane := MvPolynomial Bool (ActualKMSpinPlusWallBase K)

def actualKMSpinPlusWallUAmbientSpecialize : OriginalSixthPolynomial K →+* ActualKMSpinPlusWallUPlane K :=
  MvPolynomial.map (actualKMSpinPlusWallRead K)

def actualKMSpinPlusWallUAmbientD : ActualKMSpinPlusWallUPlane K :=
  actualKMSpinPlusWallUAmbientSpecialize K (oldSixthPuHDenominator K)

abbrev ActualKMSpinPlusWallUAmbientOpen := Localization.Away (actualKMSpinPlusWallUAmbientD K)

def actualKMSpinPlusWallUAmbientFromBase : ActualKMSpinPlusWallBase K →+* ActualKMSpinPlusWallUAmbientOpen K :=
  (algebraMap (ActualKMSpinPlusWallUPlane K) (ActualKMSpinPlusWallUAmbientOpen K)).comp MvPolynomial.C

def actualKMSpinPlusWallOldPolyToAmbient : OldSixthPuHPolynomialRing K →+* ActualKMSpinPlusWallUAmbientOpen K :=
  localizeAlong (actualKMSpinPlusWallUAmbientSpecialize K) (oldSixthPuHDenominator K)

private abbrev actualKMSpinPlusWallUParameterArrow :
    CommRingCat.of (OriginalParameters K) ⟶ CommRingCat.of (ActualKMSpinPlusWallBase K) :=
  CommRingCat.ofHom (actualKMSpinPlusWallRead K)

private abbrev actualKMSpinPlusWallUOldScalarArrow :
    CommRingCat.of (OriginalParameters K) ⟶ CommRingCat.of (OldSixthPuHPolynomialRing K) :=
  CommRingCat.ofHom (oldSixthPuHBaseScalar K)

private abbrev actualKMSpinPlusWallUNewScalarArrow :
    CommRingCat.of (ActualKMSpinPlusWallBase K) ⟶ CommRingCat.of (ActualKMSpinPlusWallUAmbientOpen K) :=
  CommRingCat.ofHom (actualKMSpinPlusWallUAmbientFromBase K)

private abbrev actualKMSpinPlusWallULocalizeArrow :
    CommRingCat.of (OldSixthPuHPolynomialRing K) ⟶ CommRingCat.of (ActualKMSpinPlusWallUAmbientOpen K) :=
  CommRingCat.ofHom (actualKMSpinPlusWallOldPolyToAmbient K)

theorem actualKMSpinPlusWallUAmbient_polynomial_isPushout :
    IsPushout (actualKMSpinPlusWallUParameterArrow K) (actualKMSpinPlusWallUOldScalarArrow K)
      (actualKMSpinPlusWallUNewScalarArrow K) (actualKMSpinPlusWallULocalizeArrow K) := by
  let ρ := actualKMSpinPlusWallRead K
  let z := actualKMSpinPlusWallUAmbientSpecialize K
  have P : IsPushout (CommRingCat.ofHom (MvPolynomial.C : OriginalParameters K →+* OriginalSixthPolynomial K))
      (CommRingCat.ofHom ρ) (CommRingCat.ofHom z)
      (CommRingCat.ofHom (MvPolynomial.C : ActualKMSpinPlusWallBase K →+* ActualKMSpinPlusWallUPlane K)) :=
    freePolynomial_baseChange_isPushout Bool ρ
  have Q : IsPushout (principalBase (oldSixthPuHDenominator K)) (CommRingCat.ofHom z)
      (actualKMSpinPlusWallULocalizeArrow K)
      (principalTarget z (oldSixthPuHDenominator K)) :=
    principalLocalization_isPushout z (oldSixthPuHDenominator K)
  simpa only [principalBase, principalTarget, oldSixthPuHBaseScalar, actualKMSpinPlusWallUAmbientFromBase,
    actualKMSpinPlusWallUParameterArrow, actualKMSpinPlusWallUOldScalarArrow,
    actualKMSpinPlusWallUNewScalarArrow, ← CommRingCat.ofHom_comp] using (P.paste_horiz Q).flip

#print axioms actualKMSpinPlusWallUAmbient_polynomial_isPushout
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
