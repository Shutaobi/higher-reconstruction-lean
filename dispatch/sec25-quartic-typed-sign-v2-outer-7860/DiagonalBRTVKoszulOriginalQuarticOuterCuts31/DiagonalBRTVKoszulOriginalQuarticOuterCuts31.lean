import HigherReconstruction.DiagonalBRTVKoszulOriginalCubicTransfer31
import HigherReconstruction.DiagonalBRTVKoszulOriginalFlatProductDiff31
import HigherReconstruction.DiagonalBRTVKoszulOriginalCubicCutSigns31

/-! The two exterior target cuts of the original four-letter word.
The cubic leg is the actual already fixed transfer on the same SDR.
In the literal Flat chart, take one differential of each cut, retaining
the input prefix sign. Nothing here asserts a closed quartic defect. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.KoszulChoice
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.Characteristic.K HigherReconstruction.Characteristic.K.Axis.Residual
open HigherReconstruction.BarCoderivation
open scoped Classical
variable {k I : Type} [Field k] [Fintype I] {b : I → P k I} (A : Retraction b)
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 145000

def koszulQuarticOuterFront31 {p q r s u v a t : ℤ}
    (eu : q+r=u+1) (ev : r+s=v+1)
    (el : (u+1)+s=(a+1)+1) (er : q+(v+1)=(a+1)+1) (et : p+a=t)
    (x : J I p → k) (y : J I q → k) (z : J I r → k) (w : J I s → k) :
    (SideData.KoszulC b).X t :=
  koszulSign k (p-1) •
    (HExt.model b false).m et (A.s p x) (koszulTransferF331 A eu ev el er y z w)

def koszulQuarticOuterRear31 {p q r s u v a t : ℤ}
    (eu : p+q=u+1) (ev : q+r=v+1)
    (el : (u+1)+r=(a+1)+1) (er : p+(v+1)=(a+1)+1) (et : a+s=t)
    (x : J I p → k) (y : J I q → k) (z : J I r → k) (w : J I s → k) :
    (SideData.KoszulC b).X t :=
  koszulSign k ((p-1)+(q-1)+(r-1)) •
    (HExt.model b false).m et (koszulTransferF331 A eu ev el er x y z) (A.s s w)

theorem koszulQuarticOuterFront_diff31 {p q r s u v a t : ℤ}
    (eu : q+r=u+1) (ev : r+s=v+1)
    (el : (u+1)+s=(a+1)+1) (er : q+(v+1)=(a+1)+1) (et : p+a=t)
    (x : J I p → k) (y : J I q → k) (z : J I r → k) (w : J I s → k) :
    into b false (t+1) ((SideData.KoszulC b).d t (koszulQuarticOuterFront31 A eu ev el er et x y z w)) =
      Square.product (into b false p (A.s p x))
        (into b false (a+1) (koszulCubicDefect31 A eu ev el er y z w)) -
      Square.product (into b false p (A.s p x))
        (into b false (a+1) (A.s (a+1) (koszulTransferM331 A eu ev el er y z w))) := by
  have hd := eq_sub_of_add_eq (koszulTransfer_arityThree31 A eu ev el er y z w)
  rw [koszulQuarticOuterFront31,map_smul,map_smul,into_diff,into_mul,
    koszulFlatClosedLeftDiff31 A et x,smul_smul,koszulCubicFrontScalar31 (k:=k) p]
  let P₀ : Square.Flat k I := Square.product (into b false p (A.s p x))
    (into b false (a+1) ((SideData.KoszulC b).d a (koszulTransferF331 A eu ev el er y z w)))
  change (-1 : k) • P₀ = _
  calc
    _ = -P₀ := by simpa only [one_smul] using (neg_smul (1 : k) P₀)
    _ = _ := by
      dsimp only [P₀]
      rw [hd,map_sub,koszulFlatProductRightSub31,neg_sub]

theorem koszulQuarticOuterRear_diff31 {p q r s u v a t : ℤ}
    (eu : p+q=u+1) (ev : q+r=v+1)
    (el : (u+1)+r=(a+1)+1) (er : p+(v+1)=(a+1)+1) (et : a+s=t)
    (x : J I p → k) (y : J I q → k) (z : J I r → k) (w : J I s → k) :
    into b false (t+1) ((SideData.KoszulC b).d t (koszulQuarticOuterRear31 A eu ev el er et x y z w)) =
      koszulSign k ((p-1)+(q-1)+(r-1)) •
        Square.product (into b false (a+1) (A.s (a+1) (koszulTransferM331 A eu ev el er x y z)))
          (into b false s (A.s s w)) -
      koszulSign k ((p-1)+(q-1)+(r-1)) •
        Square.product (into b false (a+1) (koszulCubicDefect31 A eu ev el er x y z))
          (into b false s (A.s s w)) := by
  have hd := eq_sub_of_add_eq (koszulTransfer_arityThree31 A eu ev el er x y z)
  rw [koszulQuarticOuterRear31,map_smul,map_smul,into_diff,into_mul,
    koszulFlatClosedRightDiff31 A et _ w,hd,map_sub,koszulFlatProductLeftSub31,smul_sub]

#print axioms koszulQuarticOuterFront31
#print axioms koszulQuarticOuterRear31
#print axioms koszulQuarticOuterFront_diff31
#print axioms koszulQuarticOuterRear_diff31
end HigherReconstruction.ContactDescent.Small.KoszulChoice
end
