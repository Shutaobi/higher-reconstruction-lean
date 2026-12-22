import HigherReconstruction.DiagonalBRTVKoszulOriginalCubicTransfer31

/-! Write the actual cubic relation in the original Flat chart, balancing
the two genuine target cuts against the original two inner rows and m₃. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.KoszulChoice
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.Characteristic.K HigherReconstruction.Characteristic.K.Axis.Residual
open HigherReconstruction.BarTriangular HigherReconstruction.BarVariation HigherReconstruction.BarCoderivation
open scoped Classical
variable {k I : Type} [Field k] [Fintype I] {b : I → P k I} (A : Retraction b)
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 150000

private theorem koszulCubicBalance31 {G : Type*} [AddCommGroup G]
    (d f r a m z : G) (h : d + (f+r-a-z) = m) : d+(f+r) = a+(m+z) := by
  rw [← h]
  abel

theorem koszulTransferFlatCubicBalance31 {p q r u v n : ℤ}
    (eu : p+q=u+1) (ev : q+r=v+1) (el : (u+1)+r=(n+1)+1) (er : p+(v+1)=(n+1)+1)
    (x : J I p → k) (y : J I q → k) (z : J I r → k) :
    Square.diff b (into b false n (koszulTransferF331 A eu ev el er x y z)) +
      (koszulSign k (p-1) • Square.product (into b false p (A.s p x))
          (into b false v (koszulTransferF231 A ev y z)) +
        koszulSign k ((p-1)+(q-1)) • Square.product
          (into b false u (koszulTransferF231 A eu x y)) (into b false r (A.s r z))) =
      into b false (n+1) (koszulTransferF231 A el (koszulTransferM231 A eu x y) z) +
      (into b false (n+1) (A.s (n+1) (koszulTransferM331 A eu ev el er x y z)) +
        koszulSign k (p-1) •
          into b false (n+1) (koszulTransferF231 A er x (koszulTransferM231 A ev y z))) := by
  have h := congrArg (⇑(into b false (n+1))) (koszulTransfer_arityThree31 A eu ev el er x y z)
  simp only [map_add,map_sub,map_smul,into_diff,into_mul,koszulCubicDefect31,
    koszulCubicFront31,koszulCubicRear31,koszulCubicInnerLeft31,koszulCubicInnerRight31] at h
  exact koszulCubicBalance31 _ _ _ _ _ _ h

#print axioms koszulTransferFlatCubicBalance31
end HigherReconstruction.ContactDescent.Small.KoszulChoice
