import HigherReconstruction.DiagonalBRTVActualLiteralTwoTermFoldNaturality31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsStrictFoldClosedClass31
import HigherReconstruction.DiagonalBRTVNativeKoszulActualFoldAfterPerfFacade31
import HigherReconstruction.DiagonalBRTVActualBRTVForwardFoldRead31

/-! Realize the two-term Fold readback, including every closed literal
arrow, by the same genuine second-quotient functor. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open CategoryTheory FormalDiagonalHessian BoundedCoh PointRecovery.Morita KoszulBounded31
universe u
variable (k : Type u) [Field k] {I R : Type u} [Fintype I] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F) (a : Affine F)
set_option maxRecDepth 4300

abbrev actualSecondFoldLiteralProjectiveArrow31 {Q T : Z2.Label F}
    (x : (actualBRTVForwardLiteralTable31 k F).ZMap Q T 0) :
    literalTwoTermProjectiveCohs31 Q ⟶ literalTwoTermProjectiveCohs31 T :=
  literalKoszulStrictHom31 x

def actualSecondFoldLiteralIso31 (Q : Z2.Label F) :
    (s.nativeKoszulActualFoldAfterPerf31 a).obj (s.literalSecondK31 Q) ≅
      (⟨Q⟩ : Table.OriginalHZeroObj31 (actualBRTVForwardLiteralTable31 k F)) :=
  (s.nativeKoszulActualFoldAfterPerf_strict31 a).app (literalTwoTermProjectiveCohs31 Q) ≪≫
    literalTwoTermCohsFoldHZeroIso31 Q

theorem actualSecondFoldLiteralIso_naturality31 {Q T : Z2.Label F}
    (x : (actualBRTVForwardLiteralTable31 k F).ZMap Q T 0) :
    actualArrowSquare31
      ((s.nativeKoszulActualFoldAfterPerf31 a).map (actualBRTVForwardLiteralArrow31 k s x))
      (actualSecondFoldLiteralIso31 k s a Q).hom (actualSecondFoldLiteralIso31 k s a T).hom
      (show (⟨Q⟩ : Table.OriginalHZeroObj31 (actualBRTVForwardLiteralTable31 k F)) ⟶ ⟨T⟩
        from Table.degreeZero x) := by
  let j := s.nativeKoszulActualFoldAfterPerf_strict31 a
  let f := actualSecondFoldLiteralProjectiveArrow31 k x
  have e := actualKoszulCohsStrictFold_closedClass31 f
  have hf := j.hom.naturality f
  rw [e] at hf
  have h₂ := literalTwoTermFoldHZeroIso_naturality31 x
  rw [← literalTwoTermFoldHZeroCompare_hom31 Q, ← literalTwoTermFoldHZeroCompare_hom31 T] at h₂
  exact actualArrowSquare_join31 hf h₂

def actualSecondFoldLiteralRead31 :
    ActualBRTVForwardFoldRead31 k s (s.nativeKoszulActualFoldAfterPerf31 a) where
  iso := actualSecondFoldLiteralIso31 k s a
  read := actualSecondFoldLiteralIso_naturality31 k s a

#print axioms actualSecondFoldLiteralIso31
#print axioms actualSecondFoldLiteralIso_naturality31
#print axioms actualSecondFoldLiteralRead31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
