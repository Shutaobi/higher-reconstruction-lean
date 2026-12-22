import HigherReconstruction.DiagonalBRTVKoszulOriginalBinaryFlat31

/-! Read the differential of multiplication by a closed original Koszul
section in the actual Flat chart (left and right). -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.KoszulChoice
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.Characteristic.K HigherReconstruction.Characteristic.K.Axis.Residual
open HigherReconstruction.BarCoderivation
open scoped Classical
variable {k I : Type} [Field k] [Fintype I] {b : I → P k I} (A : Retraction b)
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 135000

theorem koszulFlatClosedLeftDiff31 {p q n : ℤ} (e : p+q=n)
    (x : J I p → k) (y : (SideData.KoszulC b).X q) :
    Square.diff b (Square.product (into b false p (A.s p x)) (into b false q y)) =
      koszulSign k p • Square.product (into b false p (A.s p x))
        (into b false (q+1) ((SideData.KoszulC b).d q y)) := by
  rw [← into_mul b e (A.s p x) y,← into_diff b]
  have h := (HExt.model b false).leibniz e (A.s p x) y
  rw [A.ds p x,map_zero,LinearMap.zero_apply,zero_add] at h
  rw [h,Characteristic.DiagonalBar.twist_as_sign (k:=k) p,map_smul,into_mul]

theorem koszulFlatClosedRightDiff31 {p q n : ℤ} (e : p+q=n)
    (x : (SideData.KoszulC b).X p) (y : J I q → k) :
    Square.diff b (Square.product (into b false p x) (into b false q (A.s q y))) =
      Square.product (into b false (p+1) ((SideData.KoszulC b).d p x)) (into b false q (A.s q y)) := by
  rw [← into_mul b e x (A.s q y),← into_diff b]
  have h := (HExt.model b false).leibniz e x (A.s q y)
  rw [A.ds q y,map_zero,DiagonalEnriched.twist_zero,add_zero] at h
  rw [h,into_mul]

theorem koszulTransferFlatF2_diff31 {p q n : ℤ} (e : p+q=n+1)
    (x : J I p → k) (y : J I q → k) :
    into b false (n+1) ((SideData.KoszulC b).d n (koszulTransferF231 A e x y)) =
      into b false (n+1) (A.s (n+1) (koszulTransferM231 A e x y)) -
        koszulSign k (p-1) • Square.product (into b false p (A.s p x))
          (into b false q (A.s q y)) := by
  rw [into_diff]
  exact eq_sub_of_add_eq (koszulTransferFlatArityTwo31 A e x y)

theorem koszulFlatProductLeftSub31 (x y z : Square.Flat k I) :
    Square.product (x-y) z = Square.product x z - Square.product y z := by
  have h := Square.left_add (x-y) y z
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

theorem koszulFlatProductRightSub31 (x y z : Square.Flat k I) :
    Square.product x (y-z) = Square.product x y - Square.product x z := by
  have h := Square.right_add x (y-z) z
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

#print axioms koszulFlatClosedLeftDiff31
#print axioms koszulFlatClosedRightDiff31
#print axioms koszulTransferFlatF2_diff31
#print axioms koszulFlatProductLeftSub31
#print axioms koszulFlatProductRightSub31
end HigherReconstruction.ContactDescent.Small.KoszulChoice
