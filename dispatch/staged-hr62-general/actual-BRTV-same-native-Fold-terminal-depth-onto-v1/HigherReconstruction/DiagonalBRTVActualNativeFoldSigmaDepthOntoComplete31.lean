import HigherReconstruction.DiagonalBRTVActualSecondFoldLiteralRead31
import HigherReconstruction.DiagonalBRTVActualSigmaDepthOntoFromFold31

/-! Complete the ordinary identification for the actual native H₂
with no new Fold-readback input. The CW comparison and precisely the
named Buchweitz MCM density and Hom surjectivity remain explicit. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open CategoryTheory FormalDiagonalHessian BoundedCoh PointRecovery.Morita
universe u
variable (k : Type u) [Field k] {I R : Type u} [Fintype I] [CommRing R] [Algebra k R]
  [IsLocalRing R] {F : P k I} (s : Fibre k R F) (a : Affine F)
set_option maxRecDepth 4300

def actualNativeFoldAfterPerfInverseSigmaDepthOnto31
    (hCW : CW93PublishedFiniteStatement31 k R) (d : ℕ) (hcard : Fintype.card I = d+1)
    (hObj : SecondDerivedMCMStalkCover31 R d) (hOn : SecondDerivedEntryCokMapsOnto31 k s) :=
  let w := actualSecondFoldLiteralRead31 k s a
  actualNativeFoldAfterPerfInverseSigma31 k s a hCW
    (actualSYReferenceSigmaIsEquivalence_of_depth_onto_fold31 k s a hCW d hcard hObj hOn w) w

theorem actualNativeFoldAfterPerf_isEquivalence_of_depth_onto31
    (hCW : CW93PublishedFiniteStatement31 k R) (d : ℕ) (hcard : Fintype.card I = d+1)
    (hObj : SecondDerivedMCMStalkCover31 R d) (hOn : SecondDerivedEntryCokMapsOnto31 k s) :
    (s.nativeKoszulActualFoldAfterPerf31 a).IsEquivalence := by
  let N := s.nativeKoszulAfterPerfEquiv_affine31 a
  let C := actualSYReferenceSecondEquiv31 k s hCW
  letI : (nativeKSecondToActualSY_affine31 k s a).IsEquivalence := by
    change (N.inverse ⋙ C.functor).IsEquivalence
    infer_instance
  exact Functor.isEquivalence_of_iso
    (actualNativeFoldAfterPerfInverseSigmaDepthOnto31 k s a hCW d hcard hObj hOn).symm

#print axioms actualNativeFoldAfterPerfInverseSigmaDepthOnto31
#print axioms actualNativeFoldAfterPerf_isEquivalence_of_depth_onto31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
