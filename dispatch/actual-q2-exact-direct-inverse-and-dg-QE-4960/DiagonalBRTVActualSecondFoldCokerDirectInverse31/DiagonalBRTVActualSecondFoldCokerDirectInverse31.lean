import HigherReconstruction.DiagonalBRTVActualSecondFoldCokerDirectSquare31

/-! Use the very same native coker midpoint and step that occur in
the physically checked direct Fold square. The only alias change is
made in the augmentation square, before applying Fold. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open CategoryTheory FormalDiagonalHessian BoundedCoh PointRecovery.Morita KoszulBounded31
open DiagonalClasses (exacts)
universe u
variable (k : Type u) [Field k] {I R : Type u} [Fintype I] [CommRing R] [Algebra k R]
  [IsLocalRing R] {F : P k I} (s : Fibre k R F) (a : Affine F)
set_option maxRecDepth 4300

omit [Fintype I] [IsLocalRing R] in
private theorem actualSecondFoldCokerDirectStep_eq31 {Q T : Z2.Label F}
    (x : (actualBRTVForwardLiteralTable31 k F).ZMap Q T 0) :
    typedLiteralSYBeforeCokerMap31 k s x =
      (actualSYReferenceSecondFunctor31 k (R:=R)).map (actualBRTVForwardNativeCokerArrow31 k s x) :=
  rfl

variable (hCW : CW93PublishedFiniteStatement31 k R)

def actualSecondFoldCokerDirectPresented31 :
    ActualPresentedInverseData31 (actualSYReferenceLiteralCokerFunctor31 k s a)
      (actualNativeFoldFromSY31 k s a hCW) where
  Rep Q T := (actualBRTVForwardLiteralTable31 k F).ZMap Q.val T.val 0
  cls x := Table.degreeZero x
  surj Q T := (exacts ((actualBRTVForwardLiteralTable31 k F).hom Q.val T.val) 0).mkQ_surjective
  mid Q := (actualSYReferenceSecondFunctor31 k (R:=R)).obj (s.literalCokerSecondR31 Q.val)
  step x := (actualSYReferenceSecondFunctor31 k (R:=R)).map (actualBRTVForwardNativeCokerArrow31 k s x)
  aug Q := (actualSYReferenceSecondFunctor_coherentIso31 k).app (typedLiteralCokerCoherent31 k s Q.val)
  fold Q := actualSecondFoldCokerDirectMidIso31 k s a hCW Q.val
  augSq x := actualSecondFoldCokerDirectStep_eq31 k s x ▸ typedLiteralSYCoker_naturality31 k s a x
  foldSq {Q T} x := actualSecondFoldCokerDirectMidSquare31 k s a hCW (Q:=Q.val) (T:=T.val) x

def actualSecondFoldCokerDirectInverseLaw31 :=
  (actualSecondFoldCokerDirectPresented31 k s a hCW).inverseLaw

#print axioms actualSecondFoldCokerDirectStep_eq31
#print axioms actualSecondFoldCokerDirectPresented31
#print axioms actualSecondFoldCokerDirectInverseLaw31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
