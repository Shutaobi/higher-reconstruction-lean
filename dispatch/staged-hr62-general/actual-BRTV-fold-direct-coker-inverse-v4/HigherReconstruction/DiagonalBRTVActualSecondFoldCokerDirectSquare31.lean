import HigherReconstruction.DiagonalBRTVActualSecondLiteralRawAugSquare31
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

def actualSecondFoldCokerDirectIso31 (Q : Z2.Label F) :=
  (s.nativeKoszulActualFoldAfterPerf31 a).mapIso (s.literalKSecondAugIso31 Q a).symm ≪≫
    actualSecondFoldLiteralIso31 k s a Q

def actualSecondFoldCokerDirectSquare31 {Q T : Z2.Label F}
    (x : (actualBRTVForwardLiteralTable31 k F).ZMap Q T 0) :=
  let sq := nativeSecondLiteralAugStrictSquare31 k s a x
  actualArrowSquare_join31 (actualArrowSquare_mapFunctor31 (s.nativeKoszulActualFoldAfterPerf31 a) sq)
    (actualSecondFoldLiteralIso_naturality31 k s a x)

variable (hCW : CW93PublishedFiniteStatement31 k R)

def actualSecondFoldCokerDirectMidIso31 (Q : Z2.Label F) :=
  (actualNativeFoldFromSY_fac31 k s a hCW).app (s.literalCokerSecondR31 Q) ≪≫
    actualSecondFoldCokerDirectIso31 k s a Q

def actualSecondFoldCokerDirectMidSquare31 {Q T : Z2.Label F}
    (x : (actualBRTVForwardLiteralTable31 k F).ZMap Q T 0) :=
  let e := actualNativeFoldFromSY_fac31 k s a hCW
  let f := actualBRTVForwardNativeCokerArrow31 k s x
  actualArrowSquare_join31 (actualArrowSquare_naturality31 e f rfl)
    (actualSecondFoldCokerDirectSquare31 k s a x)

#print axioms actualSecondFoldCokerDirectIso31
#print axioms actualSecondFoldCokerDirectSquare31
#print axioms actualSecondFoldCokerDirectMidIso31
#print axioms actualSecondFoldCokerDirectMidSquare31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
