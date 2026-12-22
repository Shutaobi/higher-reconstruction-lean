import HigherReconstruction.DiagonalBRTVKoszulOriginalBinaryTransfer31

/-! The three all-target products in the quartet of original letters
cancel by associativity on the very same Flat products. The middle
arguments use the genuine binary rows on xy, yz, zw, not new rows. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.KoszulChoice
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.Characteristic.K HigherReconstruction.Characteristic.K.Axis.Residual
open HigherReconstruction.BarCoderivation
open scoped Classical
variable {k I : Type} [Field k] [Fintype I] {b : I → P k I}
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 135000

theorem koszulQuarticFlatPureTargets_match31 (A : Retraction b)
    {p q r s u v l : ℤ} (exy : p+q=u+1) (eyz : q+r=v+1) (ezw : r+s=l+1)
    (x : J I p → k) (y : J I q → k) (z : J I r → k) (w : J I s → k) :
    let X := into b false p (A.s p x)
    let Y := into b false q (A.s q y)
    let Z := into b false r (A.s r z)
    let W := into b false s (A.s s w)
    let fxy := into b false u (koszulTransferF231 A exy x y)
    let fyz := into b false v (koszulTransferF231 A eyz y z)
    let fzw := into b false l (koszulTransferF231 A ezw z w)
    koszulSign k (q-1) • Square.product X (Square.product Y fzw) +
      koszulSign k ((q-1)+(r-1)) • Square.product X (Square.product fyz W) +
      koszulSign k (r-1) • Square.product fxy (Square.product Z W) =
    koszulSign k (q-1) • Square.product (Square.product X Y) fzw +
      koszulSign k ((q-1)+(r-1)) • Square.product (Square.product X fyz) W +
      koszulSign k (r-1) • Square.product (Square.product fxy Z) W := by
  dsimp only
  simp only [Square.associative]

#print axioms koszulQuarticFlatPureTargets_match31
end HigherReconstruction.ContactDescent.Small.KoszulChoice
end
