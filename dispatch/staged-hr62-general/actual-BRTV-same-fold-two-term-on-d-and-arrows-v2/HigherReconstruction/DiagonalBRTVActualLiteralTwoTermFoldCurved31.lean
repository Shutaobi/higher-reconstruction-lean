import HigherReconstruction.DiagonalBRTVActualLiteralTwoTermFoldTotal31

/-! On the actual total of the original bounded two-term lift,
Fold's two operators are precisely the original δ₁ and δ₀ under
the same closed-slot coordinates. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open FormalDiagonalHessian BoundedCoh KoszulBounded31
open PointRecovery.Morita SYStalk.StalkBounded
universe u
variable {k I : Type u} [Field k] {F : P k I}
set_option maxRecDepth 4300

theorem literalFoldTwoTermIntoTotal_d31 (Q : Z2.Label F) (z : twoTermPsiCarrier31 Q) :
    foldTotalD31 (literalKoszulObj31 Q) (literalFoldTwoTermIntoTotal31 Q z) =
      literalFoldTwoTermIntoTotal31 Q (twoTermPsiD31 Q z) := by
  rw [literalFoldTwoTermIntoTotal_read31,map_add,foldTotalD_on31,foldTotalD_on31,
    literalFoldTwoTermIntoTotal_read31]
  have hh : Subsingleton ((literalKoszulComplex31 Q).cochain.X 1) :=
    ordinaryStalkCone31_outside (R:=P k I) (M:=literalKoszulOdd31 Q) (N:=literalKoszulEven31 Q)
      Q.down.d₁ 1 (by decide) (by decide)
  have hz : (literalKoszulComplex31 Q).cochain.d 0 z.1 = 0 := hh.allEq _ _
  change foldTotalIn31 (literalKoszulObj31 Q) 1 ((literalKoszulComplex31 Q).cochain.d 0 z.1) +
    foldTotalIn31 (literalKoszulObj31 Q) 0 (twoTermPsiDComponent31 Q z.2) =
    foldTotalIn31 (literalKoszulObj31 Q) 0 (twoTermPsiDComponent31 Q z.2) +
      foldTotalIn31 (literalKoszulObj31 Q) (-1) 0
  rw [hz,map_zero,zero_add,map_zero,add_zero]

theorem literalFoldTwoTermIntoTotal_h31 (Q : Z2.Label F) (z : twoTermPsiCarrier31 Q) :
    foldTotalH31 (literalKoszulObj31 Q) (literalFoldTwoTermIntoTotal31 Q z) =
      literalFoldTwoTermIntoTotal31 Q (twoTermPsiH31 Q z) := by
  rw [literalFoldTwoTermIntoTotal_read31,map_add,foldTotalH_on31,foldTotalH_on31,
    literalFoldTwoTermIntoTotal_read31]
  change foldTotalIn31 (literalKoszulObj31 Q) (-1) (twoTermPsiHComponent31 Q z.1) +
    foldTotalIn31 (literalKoszulObj31 Q) (target (-1) (-1)) (literalKoszulH31 Q (-1) z.2) =
    foldTotalIn31 (literalKoszulObj31 Q) 0 0 +
      foldTotalIn31 (literalKoszulObj31 Q) (-1) (twoTermPsiHComponent31 Q z.1)
  rw [literalKoszulH_other31 Q (-1) (by decide) z.2,map_zero,add_zero,map_zero,zero_add]

theorem literalFoldTwoTermIntoTotal_curved31 (Q : Z2.Label F) (z : twoTermPsiCarrier31 Q) :
    foldTotalCurved31 (literalKoszulObj31 Q) (literalFoldTwoTermIntoTotal31 Q z) =
      literalFoldTwoTermIntoTotal31 Q (twoTermPsiOp31 Q z) := by
  change foldTotalD31 (literalKoszulObj31 Q) (literalFoldTwoTermIntoTotal31 Q z) +
    foldTotalH31 (literalKoszulObj31 Q) (literalFoldTwoTermIntoTotal31 Q z) =
      literalFoldTwoTermIntoTotal31 Q (twoTermPsiD31 Q z + twoTermPsiH31 Q z)
  rw [literalFoldTwoTermIntoTotal_d31,literalFoldTwoTermIntoTotal_h31,map_add]

theorem literalFoldTwoTermOutOfTotal_curved31 (Q : Z2.Label F)
    (z : foldTotalCarrier31 (literalKoszulObj31 Q)) :
    literalFoldTwoTermOutOfTotal31 Q (foldTotalCurved31 (literalKoszulObj31 Q) z) =
      twoTermPsiOp31 Q (literalFoldTwoTermOutOfTotal31 Q z) := by
  let u := literalFoldTwoTermOutOfTotal31 Q z
  change literalFoldTwoTermOutOfTotal31 Q (foldTotalCurved31 (literalKoszulObj31 Q) z) = twoTermPsiOp31 Q u
  calc
    _ = literalFoldTwoTermOutOfTotal31 Q
        (foldTotalCurved31 (literalKoszulObj31 Q) (literalFoldTwoTermIntoTotal31 Q u)) :=
      congrArg (fun w => literalFoldTwoTermOutOfTotal31 Q (foldTotalCurved31 (literalKoszulObj31 Q) w))
        (literalFoldTwoTermOutOfTotal_left31 Q z).symm
    _ = literalFoldTwoTermOutOfTotal31 Q (literalFoldTwoTermIntoTotal31 Q (twoTermPsiOp31 Q u)) :=
      congrArg (literalFoldTwoTermOutOfTotal31 Q) (literalFoldTwoTermIntoTotal_curved31 Q u)
    _ = _ := literalFoldTwoTermOutOfTotal_right31 Q (twoTermPsiOp31 Q u)

#print axioms literalFoldTwoTermIntoTotal_d31
#print axioms literalFoldTwoTermIntoTotal_h31
#print axioms literalFoldTwoTermOutOfTotal_curved31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
