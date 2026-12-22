import HigherReconstruction.DiagonalBRTVActualLiteralTwoTermFoldParitySquares31
import HigherReconstruction.DiagonalBRTVLiteralKoszulTermProjective31
import HigherReconstruction.DiagonalBRTVFiniteMFFrameDZero31
import HigherReconstruction.DiagonalBRTVShapeParityLiteralInverse31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsFoldLiteralLinear31

/-! The original two-term δ₁ strict K lift, folded by the real
projective Cohs Fold, is closed-isomorphic to its original literal
label. Both maps are exact matrices in the original table. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open FormalDiagonalHessian BoundedCoh KoszulBounded31 PointRecovery.Morita CategoryTheory
universe u
variable {k I : Type u} [Field k] [Fintype I] {F : P k I}
set_option maxRecDepth 4350

def literalTwoTermProjectiveCohs31 (Q : Z2.Label F) : actualKoszulFiniteProjectiveObj31 F :=
  ⟨literalKoszulObj31 Q,fun i => (literalKoszulTerm_finite_projective31 Q i).2⟩

private abbrev literalTwoTermCohsFoldPrep31 (Q : Z2.Label F) :=
  foldTotalFiniteMF31 (literalKoszulObj31 Q) (literalTwoTermProjectiveCohs31 Q).property

def literalTwoTermCohsFoldFrameEven31 (Q : Z2.Label F) :
    (actualCohsFoldLabel31 (literalTwoTermProjectiveCohs31 Q)).down.size.part (P k I) 0 ≃ₗ[P k I]
      foldParityRange31 (literalKoszulObj31 Q) 0 :=
  Z2.FiniteMF.frameEvenPartEquiv31 (Q:=literalTwoTermCohsFoldPrep31 Q)
    (foldFramedBasis31 (literalKoszulObj31 Q) (literalTwoTermProjectiveCohs31 Q).property 0)
    (foldFramedBasis31 (literalKoszulObj31 Q) (literalTwoTermProjectiveCohs31 Q).property 1)

def literalTwoTermCohsFoldFrameOdd31 (Q : Z2.Label F) :
    (actualCohsFoldLabel31 (literalTwoTermProjectiveCohs31 Q)).down.size.part (P k I) (-1) ≃ₗ[P k I]
      foldParityRange31 (literalKoszulObj31 Q) 1 :=
  Z2.FiniteMF.frameOddPartEquiv31 (Q:=literalTwoTermCohsFoldPrep31 Q)
    (foldFramedBasis31 (literalKoszulObj31 Q) (literalTwoTermProjectiveCohs31 Q).property 0)
    (foldFramedBasis31 (literalKoszulObj31 Q) (literalTwoTermProjectiveCohs31 Q).property 1)

private theorem literalTwoTermCohsFoldFrame_d₀31 (Q : Z2.Label F)
    (x : (actualCohsFoldLabel31 (literalTwoTermProjectiveCohs31 Q)).down.size.part (P k I) 0) :
    literalTwoTermCohsFoldFrameOdd31 Q ((actualCohsFoldLabel31 (literalTwoTermProjectiveCohs31 Q)).down.d₀ x) =
      foldParityRangeD31 (literalKoszulObj31 Q) 0 1 (by decide) (literalTwoTermCohsFoldFrameEven31 Q x) :=
  Z2.FiniteMF.framePart_d₀31
    (foldFramedBasis31 (literalKoszulObj31 Q) (literalTwoTermProjectiveCohs31 Q).property 0)
    (foldFramedBasis31 (literalKoszulObj31 Q) (literalTwoTermProjectiveCohs31 Q).property 1) x

private theorem literalTwoTermCohsFoldFrame_d₁31 (Q : Z2.Label F)
    (x : (actualCohsFoldLabel31 (literalTwoTermProjectiveCohs31 Q)).down.size.part (P k I) (-1)) :
    literalTwoTermCohsFoldFrameEven31 Q ((actualCohsFoldLabel31 (literalTwoTermProjectiveCohs31 Q)).down.d₁ x) =
      foldParityRangeD31 (literalKoszulObj31 Q) 1 0 (by decide) (literalTwoTermCohsFoldFrameOdd31 Q x) :=
  Z2.FiniteMF.framePart_d₁31
    (foldFramedBasis31 (literalKoszulObj31 Q) (literalTwoTermProjectiveCohs31 Q).property 0)
    (foldFramedBasis31 (literalKoszulObj31 Q) (literalTwoTermProjectiveCohs31 Q).property 1) x

def literalTwoTermCohsFoldFactorEquiv31 (Q : Z2.Label F) :
    Z2.ShapeParityFactorEquiv31 (actualCohsFoldLabel31 (literalTwoTermProjectiveCohs31 Q)).down Q.down where
  even := (literalTwoTermCohsFoldFrameEven31 Q).trans (literalFoldTwoTermEvenPart31 Q)
  odd := (literalTwoTermCohsFoldFrameOdd31 Q).trans (literalFoldTwoTermOddPart31 Q)
  d₀ := by
    apply LinearMap.ext
    intro x
    exact ((congrArg (literalFoldTwoTermOddPart31 Q) (literalTwoTermCohsFoldFrame_d₀31 Q x)).trans
      (literalFoldTwoTerm_d₀_part31 Q (literalTwoTermCohsFoldFrameEven31 Q x))).symm
  d₁ := by
    apply LinearMap.ext
    intro x
    exact ((congrArg (literalFoldTwoTermEvenPart31 Q) (literalTwoTermCohsFoldFrame_d₁31 Q x)).trans
      (literalFoldTwoTerm_d₁_part31 Q (literalTwoTermCohsFoldFrameOdd31 Q x))).symm

def literalTwoTermCohsFoldHZeroIso31 (Q : Z2.Label F) :
    (⟨actualCohsFoldLabel31 (literalTwoTermProjectiveCohs31 Q)⟩ :
      Table.OriginalHZeroObj31 (Z2.literal (algebraMap k (P k I)) F).dg) ≅ ⟨Q⟩ :=
  Z2.shapeParityLiteralHZeroIso31 (algebraMap k (P k I)) (literalTwoTermCohsFoldFactorEquiv31 Q)

#print axioms literalTwoTermProjectiveCohs31
#print axioms literalTwoTermCohsFoldFactorEquiv31
#print axioms literalTwoTermCohsFoldHZeroIso31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
