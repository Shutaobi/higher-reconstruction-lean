import HigherReconstruction.DiagonalBRTVActualLiteralTwoTermFoldParitySquares31
import HigherReconstruction.DiagonalBRTVLiteralKoszulTermProjective31
import HigherReconstruction.DiagonalBRTVFiniteMFFrameShapeParityFactorEquiv31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsFoldLiteralLinear31

/-! The genuine two-term strict K object and the original parity
factor use the actual Cohs Fold and exactly the chosen literal label. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open FormalDiagonalHessian BoundedCoh KoszulBounded31 PointRecovery.Morita CategoryTheory
universe u
variable {k I : Type u} [Field k] [Fintype I] {F : P k I}
set_option maxRecDepth 4350

def literalTwoTermProjectiveCohs31 (Q : Z2.Label F) : actualKoszulFiniteProjectiveObj31 F :=
  ⟨literalKoszulObj31 Q,fun i => (literalKoszulTerm_finite_projective31 Q i).2⟩

private abbrev literalTwoTermCohsFoldPrep31 (Q : Z2.Label F) : Z2.FiniteMF (P k I) F :=
  foldTotalFiniteMF31 (literalKoszulObj31 Q) (literalTwoTermProjectiveCohs31 Q).property

private abbrev literalTwoTermCohsFoldBasis31 (Q : Z2.Label F) (p : ℤ) :=
  foldFramedBasis31 (literalKoszulObj31 Q) (literalTwoTermProjectiveCohs31 Q).property p

def literalTwoTermCohsFoldFrameEven31 (Q : Z2.Label F) :
    (actualCohsFoldLabel31 (literalTwoTermProjectiveCohs31 Q)).down.size.part (P k I) 0 ≃ₗ[P k I]
      foldParityRange31 (literalKoszulObj31 Q) 0 :=
  Z2.FiniteMF.frameEvenPartEquiv31 (Q:=literalTwoTermCohsFoldPrep31 Q)
    (literalTwoTermCohsFoldBasis31 Q 0) (literalTwoTermCohsFoldBasis31 Q 1)

def literalTwoTermCohsFoldFrameOdd31 (Q : Z2.Label F) :
    (actualCohsFoldLabel31 (literalTwoTermProjectiveCohs31 Q)).down.size.part (P k I) (-1) ≃ₗ[P k I]
      foldParityRange31 (literalKoszulObj31 Q) 1 :=
  Z2.FiniteMF.frameOddPartEquiv31 (Q:=literalTwoTermCohsFoldPrep31 Q)
    (literalTwoTermCohsFoldBasis31 Q 0) (literalTwoTermCohsFoldBasis31 Q 1)

def literalTwoTermCohsFoldFactorEquiv31 (Q : Z2.Label F) :
    Z2.ShapeParityFactorEquiv31 (actualCohsFoldLabel31 (literalTwoTermProjectiveCohs31 Q)).down Q.down :=
  Z2.FiniteMF.framedShapeParityFactorEquiv31 (Q:=literalTwoTermCohsFoldPrep31 Q)
    (literalTwoTermCohsFoldBasis31 Q 0) (literalTwoTermCohsFoldBasis31 Q 1) Q.down
    (literalFoldTwoTermEvenPart31 Q) (literalFoldTwoTermOddPart31 Q)
    (literalFoldTwoTerm_d₀_part31 Q) (literalFoldTwoTerm_d₁_part31 Q)

def literalTwoTermCohsFoldHZeroIso31 (Q : Z2.Label F) :
    (⟨actualCohsFoldLabel31 (literalTwoTermProjectiveCohs31 Q)⟩ :
      Table.OriginalHZeroObj31 (Z2.literal (algebraMap k (P k I)) F).dg) ≅ ⟨Q⟩ :=
  Z2.shapeParityLiteralHZeroIso31 (algebraMap k (P k I)) (literalTwoTermCohsFoldFactorEquiv31 Q)

#print axioms literalTwoTermProjectiveCohs31
#print axioms literalTwoTermCohsFoldFactorEquiv31
#print axioms literalTwoTermCohsFoldHZeroIso31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
