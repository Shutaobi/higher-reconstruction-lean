import HigherReconstruction.DiagonalBRTVKoszulOriginalBinaryTransfer31

/-! The two cross terms from the leftmost and rightmost product insertions
have exactly the same native F₂(M₂(x,y),M₂(z,w)). They differ only in sign,
with no identification of unrelated words or transferred models. -/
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

theorem koszulQuarticProductInsertionCross_zero31 {p q r s u v n : ℤ}
    (exy : p+q=u+1) (ezw : r+s=v+1)
    (e₀ e₁ : (u+1)+(v+1)=(n+1)+1)
    (x : J I p → k) (y : J I q → k) (z : J I r → k) (w : J I s → k) :
    -(koszulSign k ((p-1)+(q-1))) •
        into b false (n+1) (koszulTransferF231 A e₀
          (koszulTransferM231 A exy x y) (koszulTransferM231 A ezw z w)) +
      koszulSign k ((p-1)+(q-1)) •
        into b false (n+1) (koszulTransferF231 A e₁
          (koszulTransferM231 A exy x y) (koszulTransferM231 A ezw z w)) = 0 := by
  let c : k := koszulSign k ((p-1)+(q-1))
  let F : Square.Flat k I := into b false (n+1)
    (koszulTransferF231 A e₀ (koszulTransferM231 A exy x y) (koszulTransferM231 A ezw z w))
  first
  | exact neg_add_cancel (c • F)
  | change ((-c) • F) + c • F = 0
    have h : (-c) • F = -(c • F) := neg_smul c F
    exact (congrArg (fun f : Square.Flat k I => f + c • F) h).trans (neg_add_cancel (c • F))

#print axioms koszulQuarticProductInsertionCross_zero31
end HigherReconstruction.ContactDescent.Small.KoszulChoice
end
