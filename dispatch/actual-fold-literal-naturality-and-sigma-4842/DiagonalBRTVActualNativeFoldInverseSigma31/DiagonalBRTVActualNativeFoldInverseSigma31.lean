import HigherReconstruction.DiagonalBRTVOriginalFoldInverseSigma31
import HigherReconstruction.DiagonalBRTVActualBRTVForwardHZeroPresentedInverse31
import HigherReconstruction.DiagonalBRTVNativeKoszulActualFoldAfterPerf31
import HigherReconstruction.DiagonalBRTVActualSYReferenceSigmaEquivViaSameNativeClassicalOneWay31
import HigherReconstruction.DiagonalBRTVActualSYLiteralKoszulSecondAffine31
import HigherReconstruction.DiagonalBRTVActualKoszulSecondAffine31

/-! Identify the original native K second-quotient Fold with the
inverse of the original Sigma, on its whole ordinary category.
No dg lift of Sigma is asserted. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open CategoryTheory FormalDiagonalHessian BoundedCoh PointRecovery.Morita
universe u
variable (k : Type u) [Field k] {I R : Type u} [Fintype I] [CommRing R] [Algebra k R]
  [IsLocalRing R] {F : P k I} (s : Fibre k R F) (a : Affine F)
set_option maxRecDepth 4300

private abbrev nativeFoldSYHZero31 :=
  Table.OriginalHZeroObj31 (actualSYReferenceSingularity31 k (R:=R)).model.dg
private abbrev nativeFoldLiteralHZero31 (F : P k I) :=
  Table.OriginalHZeroObj31 (actualBRTVForwardLiteralTable31 k F)

def actualNativeFoldFromSY31 (hCW : CW93PublishedFiniteStatement31 k R) :
    nativeFoldSYHZero31 k (R:=R) ⥤ nativeFoldLiteralHZero31 k F :=
  originalFoldThroughEquiv31 (actualSYReferenceSecondEquiv31 k s hCW)
    (s.nativeKoszulAfterPerfEquiv_affine31 a) (s.nativeKoszulActualFoldAfterPerf31 a)

def actualNativeFoldFromSY_fac31 (hCW : CW93PublishedFiniteStatement31 k R) :
    actualSYReferenceSecondFunctor31 k (R:=R) ⋙ actualNativeFoldFromSY31 k s a hCW ≅
      s.nativeKoszulAfterPerf31 ⋙ s.nativeKoszulActualFoldAfterPerf31 a :=
  originalFoldThroughEquiv_fac31 (actualSYReferenceSecondEquiv31 k s hCW)
    (s.nativeKoszulAfterPerfEquiv_affine31 a) (s.nativeKoszulActualFoldAfterPerf31 a)

def actualNativeFoldFromSY_inverseLaw31 (hCW : CW93PublishedFiniteStatement31 k R)
    (w : ActualBRTVForwardFoldRead31 k s (s.nativeKoszulActualFoldAfterPerf31 a)) :
    actualSYReferenceLiteralCokerFunctor31 k s a ⋙ actualNativeFoldFromSY31 k s a hCW ≅
      𝟭 (nativeFoldLiteralHZero31 k F) :=
  actualSYBRTVInverseCokerLawFromHZeroFold31 k s a (actualNativeFoldFromSY31 k s a hCW)
    w (actualNativeFoldFromSY_fac31 k s a hCW)

def actualNativeFoldAfterPerfInverseSigma31 (hCW : CW93PublishedFiniteStatement31 k R)
    (hSigma : (actualSYReferenceLiteralCokerFunctor31 k s a).IsEquivalence)
    (w : ActualBRTVForwardFoldRead31 k s (s.nativeKoszulActualFoldAfterPerf31 a)) :
    s.nativeKoszulActualFoldAfterPerf31 a ≅
      nativeKSecondToActualSY_affine31 k s a ⋙ (actualSYLiteralCokerEquiv31 k s a hSigma).inverse :=
  originalFoldInverseSigma31 (actualSYReferenceSecondEquiv31 k s hCW)
    (s.nativeKoszulAfterPerfEquiv_affine31 a) (actualSYLiteralCokerEquiv31 k s a hSigma)
    (s.nativeKoszulActualFoldAfterPerf31 a) (actualNativeFoldFromSY_inverseLaw31 k s a hCW w)

def actualNativeFoldAfterPerfInverseNamedSigma31 (hCW : CW93PublishedFiniteStatement31 k R)
    (hObj : SecondDerivedPresentedStalkCover31 k s) (hMap : SecondDerivedEntryCokStableMapsOneWay31 k s)
    (w : ActualBRTVForwardFoldRead31 k s (s.nativeKoszulActualFoldAfterPerf31 a)) :
    s.nativeKoszulActualFoldAfterPerf31 a ≅ nativeKSecondToActualSY_affine31 k s a ⋙
      (actualSYLiteralCokerEquiv_of_sameNativeClassicalOneWay31 k s a hCW hObj hMap).inverse :=
  actualNativeFoldAfterPerfInverseSigma31 k s a hCW
    (actualSYReferenceSigmaIsEquivalence_of_sameNativeClassicalOneWay31 k s a hCW hObj hMap) w

#print axioms actualNativeFoldFromSY_fac31
#print axioms actualNativeFoldFromSY_inverseLaw31
#print axioms actualNativeFoldAfterPerfInverseSigma31
#print axioms actualNativeFoldAfterPerfInverseNamedSigma31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
