import HigherReconstruction.DiagonalBRTVKoszulOriginalQuarticMiddleCut31
import HigherReconstruction.DiagonalBRTVKoszulOriginalFlatProductDiff31
import HigherReconstruction.DiagonalBRTVKoszulOriginalCubicCutSigns31

/-! Put the actual 2+2 differential in the same Flat chart as the
two exterior derivatives and the three product insertions. The two
binary boundaries expand into the four prescribed products. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.KoszulChoice
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.Characteristic.K HigherReconstruction.Characteristic.K.Axis.Residual
open HigherReconstruction.BarCoderivation
open scoped Classical
variable {k I : Type} [Field k] [Fintype I] {b : I → P k I} (A : Retraction b)
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 145000

theorem koszulQuarticMiddleCut_flatDiff31 {p q r s u v t : ℤ}
    (el : p+q=u+1) (er : r+s=v+1) (et : u+v=t)
    (x : J I p → k) (y : J I q → k) (z : J I r → k) (w : J I s → k) :
    Square.diff b (into b false t (koszulQuarticMiddleCut31 A el er et x y z w)) =
      (koszulSign k ((p-1)+(q-1)) •
        Square.product (into b false (u+1) (A.s (u+1) (koszulTransferM231 A el x y)))
          (into b false v (koszulTransferF231 A er z w)) -
       koszulSign k (q-1) •
        Square.product (Square.product (into b false p (A.s p x)) (into b false q (A.s q y)))
          (into b false v (koszulTransferF231 A er z w))) -
      (Square.product (into b false u (koszulTransferF231 A el x y))
        (into b false (v+1) (A.s (v+1) (koszulTransferM231 A er z w))) -
       koszulSign k (r-1) •
        Square.product (into b false u (koszulTransferF231 A el x y))
          (Square.product (into b false r (A.s r z)) (into b false s (A.s s w)))) := by
  have hl :
      into b false (u+1) (A.s (u+1) (koszulTransferM231 A el x y) - koszulSignedLiftProduct31 A el x y) =
        into b false (u+1) (A.s (u+1) (koszulTransferM231 A el x y)) -
          koszulSign k (p-1) • Square.product (into b false p (A.s p x)) (into b false q (A.s q y)) := by
    rw [map_sub,koszulSignedLiftProduct31,map_smul,koszulLiftProduct31,into_mul]
  have hr :
      into b false (v+1) (A.s (v+1) (koszulTransferM231 A er z w) - koszulSignedLiftProduct31 A er z w) =
        into b false (v+1) (A.s (v+1) (koszulTransferM231 A er z w)) -
          koszulSign k (r-1) • Square.product (into b false r (A.s r z)) (into b false s (A.s s w)) := by
    rw [map_sub,koszulSignedLiftProduct31,map_smul,koszulLiftProduct31,into_mul]
  have h := congrArg (⇑(into b false (t+1))) (koszulQuarticMiddleCut_diff31 A el er et x y z w)
  rw [into_diff,map_sub,map_smul] at h
  rw [into_mul,into_mul,hl,hr] at h
  rw [koszulFlatProductLeftSub31,koszulFlatProductRightSub31,Square.left_smul,Square.right_smul,
    smul_sub,smul_smul,koszulCubicRearScalar31 (k:=k) p q] at h
  exact h

#print axioms koszulQuarticMiddleCut_flatDiff31
end HigherReconstruction.ContactDescent.Small.KoszulChoice
end
