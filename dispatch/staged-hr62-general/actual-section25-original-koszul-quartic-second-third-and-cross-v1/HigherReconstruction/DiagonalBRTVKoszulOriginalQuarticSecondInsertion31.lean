import HigherReconstruction.DiagonalBRTVKoszulOriginalCubicBalance31
import HigherReconstruction.DiagonalBRTVKoszulOriginalCubicCutSigns31

/-! The middle M₂ insertion into the original cubic Taylor row.
Multiply by the actual prefix sign of x before simplifying the two
target product signs. The differential equation is for these same
cohomology coordinates and the same chosen original SDR. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.KoszulChoice
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.Characteristic.K HigherReconstruction.Characteristic.K.Axis.Residual
open HigherReconstruction.BarCoderivation
open scoped Classical
variable {k : Type} [Field k]
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 150000

theorem koszulQuarticSecondInsertion_prefix31 {p q r u : ℤ} (e : q+r=u+1) :
    koszulSign k (p-1) * koszulSign k ((p-1)+((u+1)-1)) =
      -(koszulSign k ((q-1)+(r-1))) := by
  have h : ((u+1)-1)-1=(q-1)+(r-1) := by omega
  rw [koszulCubicPrefixAdd31 (k:=k) (p-1) ((u+1)-1),← mul_assoc,
    Characteristic.sign_square,one_mul,koszulCubicPrefixSucc31 (k:=k) ((u+1)-1),h]

variable {I : Type} [Fintype I] {b : I → P k I} (A : Retraction b)

theorem koszulQuarticSecondInsertion_balance31 {p q r s u v l n : ℤ}
    (eyz : q+r=u+1) (e₁ : p+(u+1)=v+1) (e₂ : (u+1)+s=l+1)
    (eL : (v+1)+s=(n+1)+1) (eR : p+(l+1)=(n+1)+1)
    (x : J I p → k) (y : J I q → k) (z : J I r → k) (w : J I s → k) :
    let m := koszulTransferM231 A eyz y z
    koszulSign k (p-1) •
        Square.diff b (into b false n (koszulTransferF331 A e₁ e₂ eL eR x m w)) +
      (Square.product (into b false p (A.s p x))
          (into b false l (koszulTransferF231 A e₂ m w)) +
       -(koszulSign k ((q-1)+(r-1))) •
        Square.product (into b false v (koszulTransferF231 A e₁ x m))
          (into b false s (A.s s w))) =
      koszulSign k (p-1) •
        into b false (n+1) (koszulTransferF231 A eL (koszulTransferM231 A e₁ x m) w) +
      (koszulSign k (p-1) •
         into b false (n+1) (A.s (n+1) (koszulTransferM331 A e₁ e₂ eL eR x m w)) +
       into b false (n+1) (koszulTransferF231 A eR x (koszulTransferM231 A e₂ m w))) := by
  let m := koszulTransferM231 A eyz y z
  have hv := koszulTransferFlatCubicBalance31 A e₁ e₂ eL eR x m w
  have hw := congrArg (fun f : Square.Flat k I => koszulSign k (p-1) • f) hv
  simpa only [smul_add,smul_smul,Characteristic.sign_square,one_smul,
    koszulQuarticSecondInsertion_prefix31 (k:=k) (p:=p) eyz] using hw

#print axioms koszulQuarticSecondInsertion_prefix31
#print axioms koszulQuarticSecondInsertion_balance31
end HigherReconstruction.ContactDescent.Small.KoszulChoice
end
