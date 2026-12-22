import HigherReconstruction.DiagonalBRTVKoszulOriginalQuarticM3Target31

/-! Read the already stated native M₃ target insertion equations in
the actual Flat chart by the literal homogeneous map into. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.KoszulChoice
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.Characteristic.K HigherReconstruction.Characteristic.K.Axis.Residual
open HigherReconstruction.BarCoderivation
open scoped Classical
variable {k I : Type} [Field k] [Fintype I] {b : I → P k I} (A : Retraction b)
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 145000

theorem koszulQuarticM3TargetLeft_flatBalance31 {p q r s u v a n : ℤ}
    (eu : p+q=u+1) (ev : q+r=v+1)
    (el : (u+1)+r=(a+1)+1) (er : p+(v+1)=(a+1)+1) (e : (a+1)+s=(n+1)+1)
    (x : J I p → k) (y : J I q → k) (z : J I r → k) (w : J I s → k) :
    let m := koszulTransferM331 A eu ev el er x y z
    Square.diff b (into b false (n+1) (koszulQuarticM3TargetLeft31 A eu ev el er e x y z w)) -
      koszulSign k ((p-1)+(q-1)+(r-1)) •
        Square.product (into b false (a+1) (A.s (a+1) m)) (into b false s (A.s s w)) =
      into b false ((n+1)+1) (A.s ((n+1)+1) (koszulTransferM231 A e m w)) := by
  have h := congrArg (⇑(into b false ((n+1)+1)))
    (koszulQuarticM3TargetLeft_balance31 A eu ev el er e x y z w)
  simpa only [map_sub,map_smul,into_diff,into_mul] using h

theorem koszulQuarticM3TargetRight_flatBalance31 {p q r s u v a n : ℤ}
    (eu : q+r=u+1) (ev : r+s=v+1)
    (el : (u+1)+s=(a+1)+1) (er : q+(v+1)=(a+1)+1) (e : p+(a+1)=(n+1)+1)
    (x : J I p → k) (y : J I q → k) (z : J I r → k) (w : J I s → k) :
    let m := koszulTransferM331 A eu ev el er y z w
    Square.diff b (into b false (n+1) (koszulQuarticM3TargetRight31 A eu ev el er e x y z w)) +
      Square.product (into b false p (A.s p x)) (into b false (a+1) (A.s (a+1) m)) =
      koszulSign k (p-1) •
        into b false ((n+1)+1) (A.s ((n+1)+1) (koszulTransferM231 A e x m)) := by
  have h := congrArg (⇑(into b false ((n+1)+1)))
    (koszulQuarticM3TargetRight_balance31 A eu ev el er e x y z w)
  simpa only [map_add,map_smul,into_diff,into_mul] using h

#print axioms koszulQuarticM3TargetLeft_flatBalance31
#print axioms koszulQuarticM3TargetRight_flatBalance31
end HigherReconstruction.ContactDescent.Small.KoszulChoice
end
