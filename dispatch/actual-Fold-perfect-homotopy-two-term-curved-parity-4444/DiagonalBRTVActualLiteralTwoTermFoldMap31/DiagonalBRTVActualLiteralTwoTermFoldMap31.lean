import HigherReconstruction.DiagonalBRTVActualLiteralTwoTermFoldTotal31
import HigherReconstruction.DiagonalBRTVNativeKoszulFoldMap31

/-! Exact naturality at every original literal closed matrix, under
the original two-term direct-sum coordinates. No arrows are chosen
from a quotient to prove this square. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open FormalDiagonalHessian BoundedCoh KoszulBounded31
open PointRecovery.Morita
universe u
variable {k I : Type u} [Field k] {F : P k I} {Q T : Z2.Label F}
set_option maxRecDepth 4300

theorem literalFoldTwoTermIntoTotal_map31
    (x : (Z2.literal (algebraMap k (P k I)) F).dg.ZMap Q T 0)
    (z : twoTermPsiCarrier31 Q) :
    foldTotalMap31 (literalKoszulStrictHom31 x) (literalFoldTwoTermIntoTotal31 Q z) =
      literalFoldTwoTermIntoTotal31 T (twoTermPsiMap31 x z) := by
  rw [literalFoldTwoTermIntoTotal_read31,map_add,foldTotalMap_on31,foldTotalMap_on31,
    literalFoldTwoTermIntoTotal_read31]
  let g := literalKoszulStrictHom31 x
  have h₀ : (twoTermPsiMap31 x z).1 = g.val.app 0 z.1 := rfl
  have h₁ : (twoTermPsiMap31 x z).2 = g.val.app (-1) z.2 := rfl
  rw [h₀,h₁]

theorem literalFoldTwoTermOutOfTotal_map31
    (x : (Z2.literal (algebraMap k (P k I)) F).dg.ZMap Q T 0)
    (z : foldTotalCarrier31 (literalKoszulObj31 Q)) :
    literalFoldTwoTermOutOfTotal31 T (foldTotalMap31 (literalKoszulStrictHom31 x) z) =
      twoTermPsiMap31 x (literalFoldTwoTermOutOfTotal31 Q z) := by
  let u := literalFoldTwoTermOutOfTotal31 Q z
  change literalFoldTwoTermOutOfTotal31 T (foldTotalMap31 (literalKoszulStrictHom31 x) z) =
    twoTermPsiMap31 x u
  calc
    _ = literalFoldTwoTermOutOfTotal31 T
        (foldTotalMap31 (literalKoszulStrictHom31 x) (literalFoldTwoTermIntoTotal31 Q u)) :=
      congrArg (fun w => literalFoldTwoTermOutOfTotal31 T (foldTotalMap31 (literalKoszulStrictHom31 x) w))
        (literalFoldTwoTermOutOfTotal_left31 Q z).symm
    _ = literalFoldTwoTermOutOfTotal31 T (literalFoldTwoTermIntoTotal31 T (twoTermPsiMap31 x u)) :=
      congrArg (literalFoldTwoTermOutOfTotal31 T) (literalFoldTwoTermIntoTotal_map31 x u)
    _ = _ := literalFoldTwoTermOutOfTotal_right31 T (twoTermPsiMap31 x u)

#print axioms literalFoldTwoTermIntoTotal_map31
#print axioms literalFoldTwoTermOutOfTotal_map31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
