import HigherReconstruction.DiagonalBRTVActualSecondFoldLiteralSquareCore31

/-! Pin the two spellings of the same literal projected arrow *before*
applying Fold, where the Hom is the single native K₂ carrier. Then
rebind just the augmentation square's final arrow on that carrier. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open CategoryTheory FormalDiagonalHessian BoundedCoh KoszulBounded31 PointRecovery.Morita
universe u
variable (k : Type u) [Field k] {I R : Type u} [Fintype I] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F)
set_option maxRecDepth 4300

abbrev nativeSecondLiteralProjectiveArrow31 {Q T : Z2.Label F}
    (x : (actualBRTVForwardLiteralTable31 k F).ZMap Q T 0) :
    s.literalSecondK31 Q ⟶ s.literalSecondK31 T :=
  ((actualKoszulCohsStrictInclusion31 F ⋙ q31 F) ⋙ s.qKoszulPerf31).map
    (actualSecondFoldLiteralProjectiveArrow31 k x)

omit [Fintype I] in
theorem nativeSecondLiteralProjectiveArrow_eq31 {Q T : Z2.Label F}
    (x : (actualBRTVForwardLiteralTable31 k F).ZMap Q T 0) :
    nativeSecondLiteralProjectiveArrow31 k s x = actualBRTVForwardLiteralArrow31 k s x :=
  rfl

theorem nativeSecondLiteralAugStrictSquare31 (a : Affine F) {Q T : Z2.Label F}
    (x : (actualBRTVForwardLiteralTable31 k F).ZMap Q T 0) :
    actualArrowSquare31 (D:=s.nativeKoszulSecondDerived31)
      ((s.nativeKoszulAfterPerf31).map (actualBRTVForwardNativeCokerArrow31 k s x))
      (s.literalKSecondAugIso31 Q a).inv (s.literalKSecondAugIso31 T a).inv
      (nativeSecondLiteralProjectiveArrow31 k s x) :=
  (nativeSecondLiteralProjectiveArrow_eq31 k s x).symm ▸
    actualArrowSquare_reverseIsos31 (s.literalKSecondAugIso31 Q a) (s.literalKSecondAugIso31 T a)
      (s.literalKSecondAug_naturality31 a x)

#print axioms nativeSecondLiteralProjectiveArrow_eq31
#print axioms nativeSecondLiteralAugStrictSquare31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
