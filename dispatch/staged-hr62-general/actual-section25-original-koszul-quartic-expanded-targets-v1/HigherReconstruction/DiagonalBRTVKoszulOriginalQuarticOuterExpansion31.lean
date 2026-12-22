import HigherReconstruction.DiagonalBRTVKoszulOriginalQuarticCubicTargetRead31
import HigherReconstruction.DiagonalBRTVKoszulOriginalQuarticOuterCuts31
import HigherReconstruction.DiagonalBRTVKoszulOriginalFlatProductDiff31

/-! Expand the actual cubic defect inside each original quartic
exterior derivative. The remaining products now match the original
middle-cut and product-insertion formulas in the same Flat carrier. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.KoszulChoice
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.Characteristic.K HigherReconstruction.Characteristic.K.Axis.Residual
open HigherReconstruction.BarCoderivation
open scoped Classical
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 150000

variable {k I : Type} [Field k] [Fintype I] {b : I → P k I} (A : Retraction b)

theorem koszulQuarticOuterFront_expandedDiff31 {p q r s u v a t : ℤ}
    (eu : q+r=u+1) (ev : r+s=v+1)
    (el : (u+1)+s=(a+1)+1) (er : q+(v+1)=(a+1)+1) (et : p+a=t)
    (x : J I p → k) (y : J I q → k) (z : J I r → k) (w : J I s → k) :
    into b false (t+1) ((SideData.KoszulC b).d t (koszulQuarticOuterFront31 A eu ev el er et x y z w)) =
      koszulSign k (q-1) •
        Square.product (into b false p (A.s p x))
          (Square.product (into b false q (A.s q y))
            (into b false v (koszulTransferF231 A ev z w))) +
      koszulSign k ((q-1)+(r-1)) •
        Square.product (into b false p (A.s p x))
          (Square.product (into b false u (koszulTransferF231 A eu y z)) (into b false s (A.s s w))) -
      Square.product (into b false p (A.s p x))
        (into b false (a+1) (koszulTransferF231 A el (koszulTransferM231 A eu y z) w)) -
      koszulSign k (q-1) •
        Square.product (into b false p (A.s p x))
          (into b false (a+1) (koszulTransferF231 A er y (koszulTransferM231 A ev z w))) -
      Square.product (into b false p (A.s p x))
        (into b false (a+1) (A.s (a+1) (koszulTransferM331 A eu ev el er y z w))) := by
  rw [koszulQuarticOuterFront_diff31,koszulCubicDefect_flatRead31]
  simp only [koszulFlatProductRightSub31,Square.right_add,Square.right_smul]

theorem koszulQuarticOuterRear_expandedDiff31 {p q r s u v a t : ℤ}
    (eu : p+q=u+1) (ev : q+r=v+1)
    (el : (u+1)+r=(a+1)+1) (er : p+(v+1)=(a+1)+1) (et : a+s=t)
    (x : J I p → k) (y : J I q → k) (z : J I r → k) (w : J I s → k) :
    into b false (t+1) ((SideData.KoszulC b).d t (koszulQuarticOuterRear31 A eu ev el er et x y z w)) =
      koszulSign k ((p-1)+(q-1)+(r-1)) •
        Square.product (into b false (a+1) (A.s (a+1) (koszulTransferM331 A eu ev el er x y z)))
          (into b false s (A.s s w)) -
      (koszulSign k ((q-1)+(r-1)) •
         Square.product (Square.product (into b false p (A.s p x))
           (into b false v (koszulTransferF231 A ev y z))) (into b false s (A.s s w)) +
       koszulSign k (r-1) •
         Square.product (Square.product (into b false u (koszulTransferF231 A eu x y))
           (into b false r (A.s r z))) (into b false s (A.s s w)) -
       koszulSign k ((p-1)+(q-1)+(r-1)) •
         Square.product (into b false (a+1) (koszulTransferF231 A el (koszulTransferM231 A eu x y) z))
           (into b false s (A.s s w)) -
       koszulSign k ((q-1)+(r-1)) •
         Square.product (into b false (a+1) (koszulTransferF231 A er x (koszulTransferM231 A ev y z)))
           (into b false s (A.s s w))) := by
  rw [koszulQuarticOuterRear_diff31,koszulCubicDefect_flatRead31]
  simp only [koszulFlatProductLeftSub31,Square.left_add,Square.left_smul,smul_sub,smul_add,
    smul_smul,koszulQuarticPrefixThree_timesFirst31 (k:=k) p q r,
    koszulQuarticPrefixThree_timesPair31 (k:=k) p q r]

#print axioms koszulQuarticOuterFront_expandedDiff31
#print axioms koszulQuarticOuterRear_expandedDiff31
end HigherReconstruction.ContactDescent.Small.KoszulChoice
end
