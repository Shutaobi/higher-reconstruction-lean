import HigherReconstruction.DiagonalBRTVActualSigmaFullOfNativeOnto31
import HigherReconstruction.DiagonalBRTVActualSigmaFaithfulOfNativeFold31
import HigherReconstruction.DiagonalBRTVSecondDerivedMCMStalkCoverInternalAB31

/-! The exact external ordinary hypotheses are only Buchweitz
MCM-stalk density and surjectivity. The original native Fold gives
faithfulness internally and the original ambient AB presentation
is constructed from the actual MCM depth. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open CategoryTheory FormalDiagonalHessian BoundedCoh PointRecovery.Morita
universe u
variable (k : Type u) [Field k] {I R : Type u} [Fintype I] [CommRing R] [Algebra k R]
  [IsLocalRing R] {F : P k I} (s : Fibre k R F) (a : Affine F)
set_option maxRecDepth 4300

theorem actualSYReferenceSigmaIsEquivalence_of_depth_onto_fold31
    (hCW : CW93PublishedFiniteStatement31 k R) (d : ℕ) (hcard : Fintype.card I = d+1)
    (hObj : SecondDerivedMCMStalkCover31 R d) (hOn : SecondDerivedEntryCokMapsOnto31 k s)
    (w : ActualBRTVForwardFoldRead31 k s (s.nativeKoszulActualFoldAfterPerf31 a)) :
    (actualSYReferenceLiteralCokerFunctor31 k s a).IsEquivalence :=
  actualSYReferenceSigmaIsEquivalenceOfPresentedStalks31 k s a
    (actualSYPresentedStalkCover_of_publishedCW93_31 k s hCW
      (secondDerivedPresentedStalkCover_of_mcmDepth31 k s a d hcard hObj))
    (actualSYReferenceSigmaFull_of_nativeOnto31 k s a hCW hOn)
    (actualSYReferenceSigmaFaithful_of_nativeFold31 k s a hCW w)

#print axioms actualSYReferenceSigmaIsEquivalence_of_depth_onto_fold31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
