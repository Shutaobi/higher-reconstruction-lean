import HigherReconstruction.DiagonalBRTVKoszulOriginalCubicBalance31
import HigherReconstruction.DiagonalBRTVKoszulOriginalCubicCutSigns31

/-! The rightmost M₂ insertion into the actual cubic Taylor row.
The original two-letter prefix is applied first; its two products
then have coefficients sign(q−1) and 1. No quartic closure is used. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.KoszulChoice
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.Characteristic.K HigherReconstruction.Characteristic.K.Axis.Residual
open HigherReconstruction.BarCoderivation
open scoped Classical
variable {k : Type} [Field k]
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 150000

variable {I : Type} [Fintype I] {b : I → P k I} (A : Retraction b)

theorem koszulQuarticThirdInsertion_balance31 {p q r s u v l n : ℤ}
    (ezw : r+s=u+1) (e₁ : p+q=v+1) (e₂ : q+(u+1)=l+1)
    (eL : (v+1)+(u+1)=(n+1)+1) (eR : p+(l+1)=(n+1)+1)
    (x : J I p → k) (y : J I q → k) (z : J I r → k) (w : J I s → k) :
    let m := koszulTransferM231 A ezw z w
    koszulSign k ((p-1)+(q-1)) •
        Square.diff b (into b false n (koszulTransferF331 A e₁ e₂ eL eR x y m)) +
      (koszulSign k (q-1) •
        Square.product (into b false p (A.s p x))
          (into b false l (koszulTransferF231 A e₂ y m)) +
       Square.product (into b false v (koszulTransferF231 A e₁ x y))
         (into b false (u+1) (A.s (u+1) m))) =
      koszulSign k ((p-1)+(q-1)) •
        into b false (n+1) (koszulTransferF231 A eL (koszulTransferM231 A e₁ x y) m) +
      (koszulSign k ((p-1)+(q-1)) •
         into b false (n+1) (A.s (n+1) (koszulTransferM331 A e₁ e₂ eL eR x y m)) +
       koszulSign k (q-1) •
         into b false (n+1) (koszulTransferF231 A eR x (koszulTransferM231 A e₂ y m))) := by
  let m := koszulTransferM231 A ezw z w
  have hv := koszulTransferFlatCubicBalance31 A e₁ e₂ eL eR x y m
  have hw := congrArg (fun f : Square.Flat k I => koszulSign k ((p-1)+(q-1)) • f) hv
  simpa only [smul_add,smul_smul,koszulCubicRearScalar31 (k:=k) p q,
    Characteristic.sign_square,one_smul] using hw

#print axioms koszulQuarticThirdInsertion_balance31
end HigherReconstruction.ContactDescent.Small.KoszulChoice
end
