import HigherReconstruction.DiagonalBRTVKoszulOriginalCubicTransfer31
import HigherReconstruction.DiagonalBRTVKoszulOriginalBinaryTransfer31
import HigherReconstruction.DiagonalBRTVKoszulOriginalCubicCutSigns31

/-! The two original insertions of M₃ into F₂, read as cochain
differential equations on the same Koszul SDR. The left M₃ has
suspended sign minus the three-letter prefix; the right insertion
has the outer first-letter sign and the binary first-letter sign. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.KoszulChoice
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.Characteristic.K HigherReconstruction.Characteristic.K.Axis.Residual
open HigherReconstruction.BarCoderivation
open scoped Classical
variable {k I : Type} [Field k] [Fintype I] {b : I → P k I} (A : Retraction b)
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 145000

def koszulQuarticM3TargetLeft31 {p q r s u v a n : ℤ}
    (eu : p+q=u+1) (ev : q+r=v+1)
    (el : (u+1)+r=(a+1)+1) (er : p+(v+1)=(a+1)+1) (e : (a+1)+s=(n+1)+1)
    (x : J I p → k) (y : J I q → k) (z : J I r → k) (w : J I s → k) :
    (SideData.KoszulC b).X (n+1) :=
  koszulTransferF231 A e (koszulTransferM331 A eu ev el er x y z) w

def koszulQuarticM3TargetRight31 {p q r s u v a n : ℤ}
    (eu : q+r=u+1) (ev : r+s=v+1)
    (el : (u+1)+s=(a+1)+1) (er : q+(v+1)=(a+1)+1) (e : p+(a+1)=(n+1)+1)
    (x : J I p → k) (y : J I q → k) (z : J I r → k) (w : J I s → k) :
    (SideData.KoszulC b).X (n+1) :=
  koszulSign k (p-1) • koszulTransferF231 A e x (koszulTransferM331 A eu ev el er y z w)

theorem koszulQuarticM3TargetLeft_balance31 {p q r s u v a n : ℤ}
    (eu : p+q=u+1) (ev : q+r=v+1)
    (el : (u+1)+r=(a+1)+1) (er : p+(v+1)=(a+1)+1) (e : (a+1)+s=(n+1)+1)
    (x : J I p → k) (y : J I q → k) (z : J I r → k) (w : J I s → k) :
    let m := koszulTransferM331 A eu ev el er x y z
    (SideData.KoszulC b).d (n+1) (koszulQuarticM3TargetLeft31 A eu ev el er e x y z w) -
      koszulSign k ((p-1)+(q-1)+(r-1)) • (HExt.model b false).m e (A.s (a+1) m) (A.s s w) =
      A.s ((n+1)+1) (koszulTransferM231 A e m w) := by
  let m := koszulTransferM331 A eu ev el er x y z
  have h : ((a+1)-1)-1=(p-1)+(q-1)+(r-1) := by omega
  have sign : koszulSign k ((a+1)-1) = -(koszulSign k ((p-1)+(q-1)+(r-1))) := by
    rw [koszulCubicPrefixSucc31 (k:=k) ((a+1)-1),h]
  have h₂ := koszulTransfer_arityTwo31 A e m w
  rw [koszulSignedLiftProduct31,koszulLiftProduct31,sign,neg_smul] at h₂
  simpa only [koszulQuarticM3TargetLeft31,sub_eq_add_neg] using h₂

theorem koszulQuarticM3TargetRight_balance31 {p q r s u v a n : ℤ}
    (eu : q+r=u+1) (ev : r+s=v+1)
    (el : (u+1)+s=(a+1)+1) (er : q+(v+1)=(a+1)+1) (e : p+(a+1)=(n+1)+1)
    (x : J I p → k) (y : J I q → k) (z : J I r → k) (w : J I s → k) :
    let m := koszulTransferM331 A eu ev el er y z w
    (SideData.KoszulC b).d (n+1) (koszulQuarticM3TargetRight31 A eu ev el er e x y z w) +
      (HExt.model b false).m e (A.s p x) (A.s (a+1) m) =
      koszulSign k (p-1) • A.s ((n+1)+1) (koszulTransferM231 A e x m) := by
  let m := koszulTransferM331 A eu ev el er y z w
  have h := congrArg (fun z : (SideData.KoszulC b).X ((n+1)+1) => koszulSign k (p-1) • z)
    (koszulTransfer_arityTwo31 A e x m)
  simpa only [koszulQuarticM3TargetRight31,map_smul,smul_add,
    koszulSignedLiftProduct31,koszulLiftProduct31,smul_smul,Characteristic.sign_square,one_smul] using h

#print axioms koszulQuarticM3TargetLeft_balance31
#print axioms koszulQuarticM3TargetRight_balance31
end HigherReconstruction.ContactDescent.Small.KoszulChoice
end
