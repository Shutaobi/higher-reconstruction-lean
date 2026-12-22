import HigherReconstruction.DiagonalBRTVActualLiteralTwoTermFoldParity31
import HigherReconstruction.DiagonalBRTVActualLiteralTwoTermFoldCurved31
import HigherReconstruction.DiagonalBRTVActualLiteralTwoTermFoldMap31

/-! Differential and all closed degree-zero arrows agree on the actual
even and odd components used by the original framed Fold. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open FormalDiagonalHessian BoundedCoh KoszulBounded31 PointRecovery.Morita
universe u
variable {k I : Type u} [Field k] {F : P k I}
set_option maxRecDepth 4300

theorem literalFoldTwoTerm_d₀_part31 (Q : Z2.Label F)
    (x : foldParityRange31 (literalKoszulObj31 Q) 0) :
    literalFoldTwoTermOddPart31 Q
        (foldParityRangeD31 (literalKoszulObj31 Q) 0 1 (by decide) x) =
      Q.down.d₀ (literalFoldTwoTermEvenPart31 Q x) := by
  change literalKoszulMinusOne31 Q ((literalFoldTwoTermOutOfTotal31 Q
    (foldTotalCurved31 (literalKoszulObj31 Q) x.val)).2) = _
  rw [literalFoldTwoTermOutOfTotal_curved31]
  change literalKoszulMinusOne31 Q
    (0 + twoTermPsiHComponent31 Q (literalFoldTwoTermOutOfTotal31 Q x.val).1) = _
  rw [zero_add]
  exact twoTermPsiHComponent31_read Q (literalFoldTwoTermOutOfTotal31 Q x.val).1

theorem literalFoldTwoTerm_d₁_part31 (Q : Z2.Label F)
    (x : foldParityRange31 (literalKoszulObj31 Q) 1) :
    literalFoldTwoTermEvenPart31 Q
        (foldParityRangeD31 (literalKoszulObj31 Q) 1 0 (by decide) x) =
      Q.down.d₁ (literalFoldTwoTermOddPart31 Q x) := by
  change literalKoszulZero31 Q ((literalFoldTwoTermOutOfTotal31 Q
    (foldTotalCurved31 (literalKoszulObj31 Q) x.val)).1) = _
  rw [literalFoldTwoTermOutOfTotal_curved31]
  change literalKoszulZero31 Q
    (twoTermPsiDComponent31 Q (literalFoldTwoTermOutOfTotal31 Q x.val).2 + 0) = _
  rw [add_zero]
  exact twoTermPsiDComponent31_read Q (literalFoldTwoTermOutOfTotal31 Q x.val).2

theorem literalFoldTwoTerm_map_even31 {Q T : Z2.Label F}
    (x : (Z2.literal (algebraMap k (P k I)) F).dg.ZMap Q T 0)
    (z : foldParityRange31 (literalKoszulObj31 Q) 0) :
    literalFoldTwoTermEvenPart31 T (foldParityRangeMap31 (literalKoszulStrictHom31 x) 0 z) =
      Z2.literalZeroBlock31 (algebraMap k (P k I)) x.val 0 (literalFoldTwoTermEvenPart31 Q z) := by
  change literalKoszulZero31 T ((literalFoldTwoTermOutOfTotal31 T
    (foldTotalMap31 (literalKoszulStrictHom31 x) z.val)).1) = _
  rw [literalFoldTwoTermOutOfTotal_map31]
  exact congrArg (fun y : twoTermPsiParity31 T => y.1)
    (twoTermPsiMap31_read x (literalFoldTwoTermOutOfTotal31 Q z.val))

theorem literalFoldTwoTerm_map_odd31 {Q T : Z2.Label F}
    (x : (Z2.literal (algebraMap k (P k I)) F).dg.ZMap Q T 0)
    (z : foldParityRange31 (literalKoszulObj31 Q) 1) :
    literalFoldTwoTermOddPart31 T (foldParityRangeMap31 (literalKoszulStrictHom31 x) 1 z) =
      Z2.literalZeroBlock31 (algebraMap k (P k I)) x.val (-1) (literalFoldTwoTermOddPart31 Q z) := by
  change literalKoszulMinusOne31 T ((literalFoldTwoTermOutOfTotal31 T
    (foldTotalMap31 (literalKoszulStrictHom31 x) z.val)).2) = _
  rw [literalFoldTwoTermOutOfTotal_map31]
  exact congrArg (fun y : twoTermPsiParity31 T => y.2)
    (twoTermPsiMap31_read x (literalFoldTwoTermOutOfTotal31 Q z.val))

#print axioms literalFoldTwoTerm_d₀_part31
#print axioms literalFoldTwoTerm_d₁_part31
#print axioms literalFoldTwoTerm_map_even31
#print axioms literalFoldTwoTerm_map_odd31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
