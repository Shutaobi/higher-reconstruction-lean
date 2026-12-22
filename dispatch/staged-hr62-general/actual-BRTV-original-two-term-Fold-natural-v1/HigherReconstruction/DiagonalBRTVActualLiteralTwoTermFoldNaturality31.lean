import HigherReconstruction.DiagonalBRTVActualLiteralTwoTermCohsFoldIso31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsFoldFrameMapParity31
import HigherReconstruction.DiagonalBRTVShapeParityLiteralNaturalSquare31
import HigherReconstruction.DiagonalBRTVOriginalTableHZeroSquareOfClosed31

/-! Naturality of the precise two-term original Fold identification:
the two coordinate squares use actual literal δ₁/δ₀, the chosen bases,
and the original native strict lift of the same literal closed x. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open FormalDiagonalHessian BoundedCoh KoszulBounded31 PointRecovery.Morita CategoryTheory
universe u
variable {k I : Type u} [Field k] [Fintype I] {F : P k I}
set_option maxRecDepth 4300

private abbrev twoTermNaturalLiteralTable31 (F : P k I) : Table.{u,u,u+1} k (Z2.Label F) :=
  (Z2.literal (algebraMap k (P k I)) F).dg
local notation "ℒ" => twoTermNaturalLiteralTable31 F

abbrev literalTwoTermFoldSourceLabel31 (Q : Z2.Label F) : Z2.Label F :=
  actualCohsFoldLabel31 (literalTwoTermProjectiveCohs31 Q)

def literalTwoTermFoldClosed31 {Q T : Z2.Label F} (x : (ℒ).ZMap Q T 0) :
    (ℒ).ZMap (literalTwoTermFoldSourceLabel31 Q) (literalTwoTermFoldSourceLabel31 T) 0 :=
  actualCohsFoldLiteralStrictCycle31 (A:=literalTwoTermProjectiveCohs31 Q)
    (B:=literalTwoTermProjectiveCohs31 T) (literalKoszulStrictHom31 x)

def literalTwoTermFoldCompareClosed31 (Q : Z2.Label F) :
    (ℒ).ZMap (literalTwoTermFoldSourceLabel31 Q) Q 0 :=
  Z2.shapeParityLiteralForward31 (algebraMap k (P k I)) (literalTwoTermCohsFoldFactorEquiv31 Q)

theorem literalTwoTermFoldClosed_naturality31 {Q T : Z2.Label F} (x : (ℒ).ZMap Q T 0) :
    (ℒ).zcomp (zero_add (0:ℤ)) (literalTwoTermFoldCompareClosed31 T) (literalTwoTermFoldClosed31 x) =
      (ℒ).zcomp (zero_add (0:ℤ)) x (literalTwoTermFoldCompareClosed31 Q) := by
  let A := literalTwoTermProjectiveCohs31 Q
  let B := literalTwoTermProjectiveCohs31 T
  let g : A.val ⟶ B.val := literalKoszulStrictHom31 x
  apply Z2.shapeParityLiteralForward_zcomp_natural31 (algebraMap k (P k I))
    (literalTwoTermCohsFoldFactorEquiv31 Q) (literalTwoTermCohsFoldFactorEquiv31 T)
    (literalTwoTermFoldClosed31 x) x
  · intro w
    exact (congrArg (literalFoldTwoTermEvenPart31 T)
        (actualCohsFoldFrame_mapEven31 (A:=A) (B:=B) g w)).trans
      (literalFoldTwoTerm_map_even31 x (actualCohsFoldFrameEvenEquiv31 A w))
  · intro w
    exact (congrArg (literalFoldTwoTermOddPart31 T)
        (actualCohsFoldFrame_mapOdd31 (A:=A) (B:=B) g w)).trans
      (literalFoldTwoTerm_map_odd31 x (actualCohsFoldFrameOddEquiv31 A w))

theorem literalTwoTermFoldHZeroIso_naturality31 {Q T : Z2.Label F} (x : (ℒ).ZMap Q T 0) :
    (show (⟨literalTwoTermFoldSourceLabel31 Q⟩ : Table.OriginalHZeroObj31 (ℒ)) ⟶
      ⟨literalTwoTermFoldSourceLabel31 T⟩ from Table.degreeZero (literalTwoTermFoldClosed31 x)) ≫
      (literalTwoTermCohsFoldHZeroIso31 T).hom =
    (literalTwoTermCohsFoldHZeroIso31 Q).hom ≫
      (show (⟨Q⟩ : Table.OriginalHZeroObj31 (ℒ)) ⟶ ⟨T⟩ from Table.degreeZero x) :=
  Table.originalHZero_square_of_zcomp31 (ℒ) (literalTwoTermFoldClosed31 x) x
    (literalTwoTermFoldCompareClosed31 Q) (literalTwoTermFoldCompareClosed31 T)
    (literalTwoTermFoldClosed_naturality31 x)

#print axioms literalTwoTermFoldClosed_naturality31
#print axioms literalTwoTermFoldHZeroIso_naturality31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
