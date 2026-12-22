import HROriginalKMOldSixthPuHPolynomial
import HROriginalKMNativeFreePolynomialBaseChange
import D5GeoKMNamedPrincipalLocalizationPushout

/-! Specialize the genuine pre-arc sixth Pu·H open along
the restriction of the original Wire field point to its own
Cartan parameters. The denominator is the same original one. -/
open CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMSixthPuHPolynomial
open HROriginalKMOriginalCartanBase HROriginalKMMarkedAffineProduct
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.NamedPrincipalBaseChange
universe u
variable {K F : Type u} [Field K] [Field F]
variable (rho : HROriginalWireBase.Surface K →+* F)

def originalOldSixthFieldCartan : OriginalParameters K →+* F :=
  rho.comp (originalBToSurface K)

def originalOldSixthFieldSpecialize : OriginalSixthPolynomial K →+* MvPolynomial Bool F :=
  MvPolynomial.map (originalOldSixthFieldCartan rho)

def originalOldSixthFieldDen : MvPolynomial Bool F :=
  originalOldSixthFieldSpecialize rho (oldSixthPuHDenominator K)

abbrev OriginalOldSixthFieldOpen := Localization.Away (originalOldSixthFieldDen rho)

local instance originalOldSixthPolynomialOpen_commRing : CommRing (OldSixthPuHPolynomialRing K) :=
  inferInstanceAs (CommRing (Localization.Away (oldSixthPuHDenominator K)))

local instance originalOldSixthFieldOpen_commRing : CommRing (OriginalOldSixthFieldOpen rho) :=
  inferInstanceAs (CommRing (Localization.Away (originalOldSixthFieldDen rho)))

def originalOldSixthFieldOpen_scalar : F →+* OriginalOldSixthFieldOpen rho :=
  (algebraMap (MvPolynomial Bool F) (OriginalOldSixthFieldOpen rho)).comp MvPolynomial.C

def originalOldSixthFieldOpen_read : OldSixthPuHPolynomialRing K →+* OriginalOldSixthFieldOpen rho :=
  localizeAlong (originalOldSixthFieldSpecialize rho) (oldSixthPuHDenominator K)

theorem originalOldSixthFieldOpen_isPushout :
    IsPushout (CommRingCat.ofHom (originalOldSixthFieldCartan rho))
      (CommRingCat.ofHom (oldSixthPuHBaseScalar K))
      (CommRingCat.ofHom (originalOldSixthFieldOpen_scalar rho))
      (CommRingCat.ofHom (originalOldSixthFieldOpen_read rho)) := by
  have P : IsPushout (CommRingCat.ofHom (MvPolynomial.C : OriginalParameters K →+* OriginalSixthPolynomial K))
      (CommRingCat.ofHom (originalOldSixthFieldCartan rho))
      (CommRingCat.ofHom (originalOldSixthFieldSpecialize rho))
      (CommRingCat.ofHom (MvPolynomial.C : F →+* MvPolynomial Bool F)) :=
    freePolynomial_baseChange_isPushout Bool (originalOldSixthFieldCartan rho)
  have Q : IsPushout (principalBase (oldSixthPuHDenominator K))
      (CommRingCat.ofHom (originalOldSixthFieldSpecialize rho))
      (CommRingCat.ofHom (originalOldSixthFieldOpen_read rho))
      (principalTarget (originalOldSixthFieldSpecialize rho) (oldSixthPuHDenominator K)) :=
    principalLocalization_isPushout (originalOldSixthFieldSpecialize rho) (oldSixthPuHDenominator K)
  have h := (P.paste_horiz Q).flip
  simpa only [principalBase, principalTarget, oldSixthPuHBaseScalar, originalOldSixthFieldOpen_scalar,
    ← CommRingCat.ofHom_comp] using h

#print axioms originalOldSixthFieldOpen_isPushout
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMSixthPuHPolynomial
end
