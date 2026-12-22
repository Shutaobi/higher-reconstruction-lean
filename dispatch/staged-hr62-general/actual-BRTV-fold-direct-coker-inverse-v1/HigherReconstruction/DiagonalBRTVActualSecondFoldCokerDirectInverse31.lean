import HigherReconstruction.DiagonalBRTVActualSecondFoldLiteralSquareCore31
import HigherReconstruction.DiagonalBRTVActualNativeFoldInverseSigma31

/-! Direct whole-cokernel comparison. Use the proven actual two-term
strict Fold square and the true augmentation before taking the
representative quotient, without asking for a second Fold-read
record that restates the same enormous dependent H⁰ square. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open CategoryTheory FormalDiagonalHessian BoundedCoh PointRecovery.Morita KoszulBounded31
open DiagonalClasses (exacts)
universe u
variable (k : Type u) [Field k] {I R : Type u} [Fintype I] [CommRing R] [Algebra k R]
  [IsLocalRing R] {F : P k I} (s : Fibre k R F) (a : Affine F)
set_option maxRecDepth 4300

private def actualSecondFoldCokerDirectIso31 (Q : Z2.Label F) :=
  (s.nativeKoszulActualFoldAfterPerf31 a).mapIso (s.literalKSecondAugIso31 Q a).symm ≪≫
    actualSecondFoldLiteralIso31 k s a Q

private def actualSecondFoldCokerDirectSquare31 {Q T : Z2.Label F}
    (x : (actualBRTVForwardLiteralTable31 k F).ZMap Q T 0) :=
  let i := s.literalKSecondAugIso31 Q a
  let j := s.literalKSecondAugIso31 T a
  let sq := actualArrowSquare_reverseIsos31 i j (s.literalKSecondAug_naturality31 a x)
  actualArrowSquare_join31 (actualArrowSquare_mapFunctor31 (s.nativeKoszulActualFoldAfterPerf31 a) sq)
    (actualSecondFoldLiteralIso_naturality31 k s a x)

variable (hCW : CW93PublishedFiniteStatement31 k R)

private def actualSecondFoldCokerDirectMidIso31 (Q : Z2.Label F) :=
  (actualNativeFoldFromSY_fac31 k s a hCW).app (s.literalCokerSecondR31 Q) ≪≫
    actualSecondFoldCokerDirectIso31 k s a Q

private def actualSecondFoldCokerDirectMidSquare31 {Q T : Z2.Label F}
    (x : (actualBRTVForwardLiteralTable31 k F).ZMap Q T 0) :=
  let e := actualNativeFoldFromSY_fac31 k s a hCW
  let f := actualBRTVForwardNativeCokerArrow31 k s x
  actualArrowSquare_join31 (actualArrowSquare_naturality31 e f rfl)
    (actualSecondFoldCokerDirectSquare31 k s a x)

def actualSecondFoldCokerDirectPresented31 :
    ActualPresentedInverseData31 (actualSYReferenceLiteralCokerFunctor31 k s a)
      (actualNativeFoldFromSY31 k s a hCW) where
  Rep Q T := (actualBRTVForwardLiteralTable31 k F).ZMap Q.val T.val 0
  cls x := Table.degreeZero x
  surj Q T := (exacts ((actualBRTVForwardLiteralTable31 k F).hom Q.val T.val) 0).mkQ_surjective
  mid Q := (typedCoherentSecond31 R ⋙ actualSYReferenceSecondFunctor31 k (R:=R)).obj
    (typedLiteralCokerCoherent31 k s Q.val)
  step x := typedLiteralSYBeforeCokerMap31 k s x
  aug Q := (actualSYReferenceSecondFunctor_coherentIso31 k).app (typedLiteralCokerCoherent31 k s Q.val)
  fold Q := actualSecondFoldCokerDirectMidIso31 k s a hCW Q.val
  augSq x := typedLiteralSYCoker_naturality31 k s a x
  foldSq x := actualSecondFoldCokerDirectMidSquare31 k s a hCW x

def actualSecondFoldCokerDirectInverseLaw31 :=
  (actualSecondFoldCokerDirectPresented31 k s a hCW).inverseLaw

#print axioms actualSecondFoldCokerDirectSquare31
#print axioms actualSecondFoldCokerDirectMidSquare31
#print axioms actualSecondFoldCokerDirectPresented31
#print axioms actualSecondFoldCokerDirectInverseLaw31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
