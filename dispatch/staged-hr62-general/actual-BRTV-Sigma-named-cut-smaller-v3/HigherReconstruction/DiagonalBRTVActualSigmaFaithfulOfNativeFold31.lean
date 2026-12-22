import HigherReconstruction.DiagonalBRTVOriginalFunctorFaithfulOfLeftInverse31
import HigherReconstruction.DiagonalBRTVActualNativeFoldInverseSigma31

/-! The original Fold gives faithfulness of the same canonical Sigma
on all arrows, independently of any Buchweitz kernel premise. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open CategoryTheory FormalDiagonalHessian BoundedCoh PointRecovery.Morita
universe u
variable (k : Type u) [Field k] {I R : Type u} [Fintype I] [CommRing R] [Algebra k R]
  [IsLocalRing R] {F : P k I} (s : Fibre k R F) (a : Affine F)
set_option maxRecDepth 4300

theorem actualSYReferenceSigmaFaithful_of_nativeFold31 (hCW : CW93PublishedFiniteStatement31 k R)
    (w : ActualBRTVForwardFoldRead31 k s (s.nativeKoszulActualFoldAfterPerf31 a)) :
    (actualSYReferenceLiteralCokerFunctor31 k s a).Faithful :=
  originalFunctorFaithfulOfLeftInverse31 (actualSYReferenceLiteralCokerFunctor31 k s a)
    (actualNativeFoldFromSY31 k s a hCW) (actualNativeFoldFromSY_inverseLaw31 k s a hCW w)

#print axioms actualSYReferenceSigmaFaithful_of_nativeFold31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
