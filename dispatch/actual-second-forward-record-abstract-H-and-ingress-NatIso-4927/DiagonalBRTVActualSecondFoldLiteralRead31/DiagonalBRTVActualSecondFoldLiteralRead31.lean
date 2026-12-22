import HigherReconstruction.DiagonalBRTVActualSecondFoldLiteralSquareCore31

/-! Construct the native literal readback before choosing the
complicated localized Fold. The only parameter about H is its
actual strict-source comparison, used on every closed literal map. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open CategoryTheory FormalDiagonalHessian BoundedCoh PointRecovery.Morita KoszulBounded31
universe u
variable (k : Type u) [Field k] {I R : Type u} [Fintype I] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F)
set_option maxRecDepth 4300

abbrev actualSecondFoldStrictIngress31 :=
  (actualKoszulCohsStrictInclusion31 F ⋙ q31 F) ⋙ s.qKoszulPerf31

variable (H : ActualBRTVForwardFoldFunctor31 k s)
variable (j : actualSecondFoldStrictIngress31 k s ⋙ H ≅ actualKoszulCohsStrictFold31 F)

def actualSecondFoldLiteralIsoOfFac31 (Q : Z2.Label F) :
    H.obj (s.literalSecondK31 Q) ≅ (⟨Q⟩ : Table.OriginalHZeroObj31 (actualBRTVForwardLiteralTable31 k F)) :=
  j.app (literalTwoTermProjectiveCohs31 Q) ≪≫ literalTwoTermCohsFoldHZeroIso31 Q

private def actualSecondFoldLiteralSquareOfFac31 {Q T : Z2.Label F}
    (x : (actualBRTVForwardLiteralTable31 k F).ZMap Q T 0) :=
  let f := actualSecondFoldLiteralProjectiveArrow31 k x
  let G := actualSecondFoldStrictIngress31 k s ⋙ H
  let e := Table.originalStrictHZeroReadbackNatIso_square31
    (actualKoszulFiniteProjectiveCohsTable31 F) (fun A : actualKoszulFiniteProjectiveObj31 F => A)
    (fun {_ _} g => actualCohsFoldSourceStrictCycle31 g) (fun _ => rfl)
    (fun {_ _ _} g h => actualKoszulCohsSourceStrictCycle_comp31 g h)
    (actualCohsFoldLiteralReadback31 F) G j f
  actualArrowSquare_join31 e (literalTwoTermFoldHZeroIso_naturality31 x)

def actualSecondFoldLiteralReadOfFac31 : ActualBRTVForwardFoldRead31 k s H where
  iso := actualSecondFoldLiteralIsoOfFac31 k s H j
  read {Q T} x := by
    change actualArrowSquare31
      ((actualSecondFoldStrictIngress31 k s ⋙ H).map (actualSecondFoldLiteralProjectiveArrow31 k x))
      ((j.app (literalTwoTermProjectiveCohs31 Q)).hom ≫ (literalTwoTermCohsFoldHZeroIso31 Q).hom)
      ((j.app (literalTwoTermProjectiveCohs31 T)).hom ≫ (literalTwoTermCohsFoldHZeroIso31 T).hom)
      (show (⟨Q⟩ : Table.OriginalHZeroObj31 (actualBRTVForwardLiteralTable31 k F)) ⟶ ⟨T⟩ from Table.degreeZero x)
    exact actualSecondFoldLiteralSquareOfFac31 k s H j x

variable (a : Affine F)

def actualSecondFoldLiteralRead31 :
    ActualBRTVForwardFoldRead31 k s (s.nativeKoszulActualFoldAfterPerf31 a) :=
  actualSecondFoldLiteralReadOfFac31 k s (s.nativeKoszulActualFoldAfterPerf31 a)
    (s.nativeKoszulActualFoldAfterPerf_strict31 a)

#print axioms actualSecondFoldLiteralIsoOfFac31
#print axioms actualSecondFoldLiteralSquareOfFac31
#print axioms actualSecondFoldLiteralReadOfFac31
#print axioms actualSecondFoldLiteralRead31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
