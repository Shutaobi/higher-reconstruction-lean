import HigherReconstruction.DiagonalBRTVActualSecondFoldCokerDirectInverse31
import HigherReconstruction.DiagonalBRTVActualSigmaFullOfNativeOnto31
import HigherReconstruction.DiagonalBRTVOriginalFunctorFaithfulOfLeftInverse31
import HigherReconstruction.DiagonalBRTVSecondDerivedMCMStalkCoverInternalAB31

/-! The actual native H₂ is the inverse of the actual canonical Sigma.
Only the two precise ordinary Buchweitz clauses and the canonical CW
comparison remain, using the direct original-cokernel left inverse. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open CategoryTheory FormalDiagonalHessian BoundedCoh PointRecovery.Morita
universe u
variable (k : Type u) [Field k] {I R : Type u} [Fintype I] [CommRing R] [Algebra k R]
  [IsLocalRing R] {F : P k I} (s : Fibre k R F) (a : Affine F)
variable (hCW : CW93PublishedFiniteStatement31 k R) (d : ℕ) (hcard : Fintype.card I = d+1)
variable (hObj : SecondDerivedMCMStalkCover31 R d) (hOn : SecondDerivedEntryCokMapsOnto31 k s)
set_option maxRecDepth 4300

include hCW d hcard hObj hOn in
theorem actualSYReferenceSigmaEquiv_of_directFold31 :
    (actualSYReferenceLiteralCokerFunctor31 k s a).IsEquivalence :=
  actualSYReferenceSigmaIsEquivalenceOfPresentedStalks31 k s a
    (actualSYPresentedStalkCover_of_publishedCW93_31 k s hCW
      (secondDerivedPresentedStalkCover_of_mcmDepth31 k s a d hcard hObj))
    (actualSYReferenceSigmaFull_of_nativeOnto31 k s a hCW hOn)
    (originalFunctorFaithfulOfLeftInverse31 (actualSYReferenceLiteralCokerFunctor31 k s a)
      (actualNativeFoldFromSY31 k s a hCW) (actualSecondFoldCokerDirectInverseLaw31 k s a hCW))

def actualNativeFoldExactInverseSigmaOfDirectFold31 :=
  originalFoldInverseSigma31 (actualSYReferenceSecondEquiv31 k s hCW)
    (s.nativeKoszulAfterPerfEquiv_affine31 a)
    (actualSYLiteralCokerEquiv31 k s a (actualSYReferenceSigmaEquiv_of_directFold31 k s a hCW d hcard hObj hOn))
    (s.nativeKoszulActualFoldAfterPerf31 a) (actualSecondFoldCokerDirectInverseLaw31 k s a hCW)

include hCW d hcard hObj hOn in
theorem actualNativeFold_isEquivalence_of_directCokerRead31 :
    (s.nativeKoszulActualFoldAfterPerf31 a).IsEquivalence :=
  Functor.isEquivalence_of_iso (actualNativeFoldExactInverseSigmaOfDirectFold31 k s a hCW d hcard hObj hOn).symm

#print axioms actualSYReferenceSigmaEquiv_of_directFold31
#print axioms actualNativeFoldExactInverseSigmaOfDirectFold31
#print axioms actualNativeFold_isEquivalence_of_directCokerRead31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
