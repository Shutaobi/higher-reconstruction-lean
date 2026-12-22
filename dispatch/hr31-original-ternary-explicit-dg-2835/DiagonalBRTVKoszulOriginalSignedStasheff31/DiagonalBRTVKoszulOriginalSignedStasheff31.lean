import HigherReconstruction.DiagonalBRTVKoszulOriginalProjectionProduct31

/-! The original projected m₂ satisfies the three-letter suspended
Stasheff identity. This verifies the genuine first overlap, not the
longer-word transfer. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.KoszulChoice
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.BarCoderivation
open scoped Classical
variable {k I : Type} [Field k] [Fintype I] {b : I → P k I} (A : Retraction b)
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 135000

theorem koszulCubicComposeSign31 (p q : ℤ) :
    koszulSign k (p+q-1) = -(koszulSign k (p-1) * koszulSign k (q-1)) := by
  unfold koszulSign
  split <;> split <;> split <;> first | omega | ring

theorem koszulTransferM2_stasheffThree31 {p q r u v t : ℤ}
    (eu : p+q=u+1) (ev : q+r=v+1) (el : (u+1)+r=t+1) (er : p+(v+1)=t+1)
    (x : J I p → k) (y : J I q → k) (z : J I r → k) :
    koszulTransferM231 A el (koszulTransferM231 A eu x y) z +
      koszulSign k (p-1) • koszulTransferM231 A er x (koszulTransferM231 A ev y z) = 0 := by
  have hs : koszulSign k (u+1-1) = -(koszulSign k (p-1) * koszulSign k (q-1)) := by
    rw [show (u+1)-1 = p+q-1 by omega]
    exact koszulCubicComposeSign31 p q
  have hm : (koszulSign k (p-1) * koszulSign k (q-1)) * koszulSign k (p-1) =
      koszulSign k (p-1) * (koszulSign k (p-1) * koszulSign k (q-1)) := by ring
  simp only [koszulTransferM2_unsigned31,koszulTransferProduct_leftScalar31,
    koszulTransferProduct_rightScalar31,smul_smul]
  rw [hs,koszulTransferProduct_assoc31 A eu ev el er x y z,neg_mul,hm,neg_smul,neg_add_cancel]

#print axioms koszulCubicComposeSign31
#print axioms koszulTransferM2_stasheffThree31
end HigherReconstruction.ContactDescent.Small.KoszulChoice
