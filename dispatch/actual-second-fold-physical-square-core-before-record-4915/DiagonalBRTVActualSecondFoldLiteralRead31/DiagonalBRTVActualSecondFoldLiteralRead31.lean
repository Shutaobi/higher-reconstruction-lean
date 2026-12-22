import HigherReconstruction.DiagonalBRTVActualSecondFoldLiteralSquareCore31

/-! Rebind the three explicit terms in the exact proved Fold square to
the corresponding fields of the canonical readback. This does not
rebuild the square or unfold any differential or Fold totalizer. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open CategoryTheory FormalDiagonalHessian BoundedCoh PointRecovery.Morita KoszulBounded31
universe u v w

private theorem actualFoldArrowSquare_rebind31 {C : Type v} [CategoryTheory.Category.{w} C]
    {A B U V : C} {f f' : A ⟶ B} {g : U ⟶ V}
    {i i' : A ⟶ U} {j j' : B ⟶ V}
    (h : actualArrowSquare31 f i j g) (ef : f = f') (ei : i = i') (ej : j = j') :
    actualArrowSquare31 f' i' j' g :=
  ef ▸ ei ▸ ej ▸ h

variable (k : Type u) [Field k] {I R : Type u} [Fintype I] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F) (a : Affine F)
set_option maxRecDepth 4300

private abbrev actualSecondFoldStrictBefore31 :=
  ((actualKoszulCohsStrictInclusion31 F ⋙ q31 F) ⋙ s.qKoszulPerf31) ⋙
    s.nativeKoszulActualFoldAfterPerf31 a

private theorem actualSecondFoldLiteralInput_eq31 {Q T : Z2.Label F}
    (x : (actualBRTVForwardLiteralTable31 k F).ZMap Q T 0) :
    (actualSecondFoldStrictBefore31 s a).map (actualSecondFoldLiteralProjectiveArrow31 k x) =
      (s.nativeKoszulActualFoldAfterPerf31 a).map (actualBRTVForwardLiteralArrow31 k s x) :=
  rfl

private theorem actualSecondFoldLiteralIso_hom31 (Q : Z2.Label F) :
    (actualSecondFoldLiteralIso31 k s a Q).hom =
      (s.nativeKoszulActualFoldAfterPerf_strict31 a).hom.app (literalTwoTermProjectiveCohs31 Q) ≫
        (literalTwoTermCohsFoldHZeroIso31 Q).hom :=
  rfl

def actualSecondFoldLiteralRead31 :
    ActualBRTVForwardFoldRead31 k s (s.nativeKoszulActualFoldAfterPerf31 a) where
  iso := actualSecondFoldLiteralIso31 k s a
  read {Q T} x := actualFoldArrowSquare_rebind31
    (actualSecondFoldLiteralIso_naturality31 k s a x)
    (actualSecondFoldLiteralInput_eq31 k s a x)
    (actualSecondFoldLiteralIso_hom31 k s a Q).symm (actualSecondFoldLiteralIso_hom31 k s a T).symm

#print axioms actualSecondFoldLiteralInput_eq31
#print axioms actualSecondFoldLiteralIso_hom31
#print axioms actualSecondFoldLiteralRead31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
