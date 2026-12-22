import HigherReconstruction.DiagonalBRTVActualNativeFoldInverseSigma31

/-! Use the exact named Sigma inverse, not a new equivalence premise,
to certify the already realized ordinary native H₂. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open CategoryTheory FormalDiagonalHessian BoundedCoh PointRecovery.Morita
universe u
variable (k : Type u) [Field k] {I R : Type u} [Fintype I] [CommRing R] [Algebra k R]
  [IsLocalRing R] {F : P k I} (s : Fibre k R F) (a : Affine F)
set_option maxRecDepth 4300

theorem actualNativeFoldAfterPerf_isEquivalence_of_namedSigma31
    (hCW : CW93PublishedFiniteStatement31 k R)
    (hObj : SecondDerivedPresentedStalkCover31 k s)
    (hMap : SecondDerivedEntryCokStableMapsOneWay31 k s)
    (w : ActualBRTVForwardFoldRead31 k s (s.nativeKoszulActualFoldAfterPerf31 a)) :
    (s.nativeKoszulActualFoldAfterPerf31 a).IsEquivalence := by
  let N := s.nativeKoszulAfterPerfEquiv_affine31 a
  let C := actualSYReferenceSecondEquiv31 k s hCW
  letI : (nativeKSecondToActualSY_affine31 k s a).IsEquivalence := by
    change (N.inverse ⋙ C.functor).IsEquivalence
    infer_instance
  exact Functor.isEquivalence_of_iso
    (actualNativeFoldAfterPerfInverseNamedSigma31 k s a hCW hObj hMap w).symm

#print axioms actualNativeFoldAfterPerf_isEquivalence_of_namedSigma31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
