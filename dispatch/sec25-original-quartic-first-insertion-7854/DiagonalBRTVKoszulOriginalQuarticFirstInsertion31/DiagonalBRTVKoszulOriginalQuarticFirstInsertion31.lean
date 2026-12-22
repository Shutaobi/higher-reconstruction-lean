import HigherReconstruction.DiagonalBRTVKoszulOriginalCubicBalance31
import HigherReconstruction.DiagonalBRTVKoszulOriginalCubicCutSigns31

/-! The first product insertion in the original four-letter transfer.
It is the actual F₃ evaluated on (M₂(x,y),z,w). The degree of M₂(x,y)
is p+q, so both exterior prefixes of this inserted cubic row have the
opposite sign to the corresponding 2+2 and 3+1 quartic terms.
Only this original insertion is assembled here. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.KoszulChoice
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.Characteristic.K HigherReconstruction.Characteristic.K.Axis.Residual
open HigherReconstruction.BarCoderivation
open scoped Classical
variable {k : Type} [Field k]
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 150000

theorem koszulQuarticFirstInsertion_prefix31 {p q r u : ℤ} (e : p+q=u+1) :
    koszulSign k ((u+1)-1) = -(koszulSign k ((p-1)+(q-1))) ∧
      koszulSign k (((u+1)-1)+(r-1)) = -(koszulSign k ((p-1)+(q-1)+(r-1))) := by
  have h₂ : ((u+1)-1)-1=(p-1)+(q-1) := by omega
  have h₃ : (((u+1)-1)+(r-1))-1=(p-1)+(q-1)+(r-1) := by omega
  constructor
  · rw [koszulCubicPrefixSucc31 (k:=k) ((u+1)-1),h₂]
  · rw [koszulCubicPrefixSucc31 (k:=k) (((u+1)-1)+(r-1)),h₃]

variable {I : Type} [Fintype I] {b : I → P k I} (A : Retraction b)

theorem koszulQuarticFirstInsertion_balance31 {p q r s u v l n : ℤ}
    (exy : p+q=u+1) (ezw : r+s=l+1) (e₁ : (u+1)+r=v+1)
    (eL : (v+1)+s=(n+1)+1) (eR : (u+1)+(l+1)=(n+1)+1)
    (x : J I p → k) (y : J I q → k) (z : J I r → k) (w : J I s → k) :
    let m := koszulTransferM231 A exy x y
    Square.diff b (into b false n (koszulTransferF331 A e₁ ezw eL eR m z w)) +
      (-(koszulSign k ((p-1)+(q-1))) •
        Square.product (into b false (u+1) (A.s (u+1) m))
          (into b false l (koszulTransferF231 A ezw z w)) +
       -(koszulSign k ((p-1)+(q-1)+(r-1))) •
        Square.product (into b false v (koszulTransferF231 A e₁ m z))
          (into b false s (A.s s w))) =
      into b false (n+1) (koszulTransferF231 A eL (koszulTransferM231 A e₁ m z) w) +
      (into b false (n+1) (A.s (n+1) (koszulTransferM331 A e₁ ezw eL eR m z w)) +
       -(koszulSign k ((p-1)+(q-1))) •
        into b false (n+1) (koszulTransferF231 A eR m (koszulTransferM231 A ezw z w))) := by
  let m := koszulTransferM231 A exy x y
  have hs := koszulQuarticFirstInsertion_prefix31 (k:=k) (r:=r) exy
  simpa only [hs.1,hs.2] using koszulTransferFlatCubicBalance31 A e₁ ezw eL eR m z w

#print axioms koszulQuarticFirstInsertion_prefix31
#print axioms koszulQuarticFirstInsertion_balance31
end HigherReconstruction.ContactDescent.Small.KoszulChoice
end
