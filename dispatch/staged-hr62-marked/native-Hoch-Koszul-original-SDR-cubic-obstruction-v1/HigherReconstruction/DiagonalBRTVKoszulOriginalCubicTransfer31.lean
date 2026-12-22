import HigherReconstruction.DiagonalBRTVKoszulOriginalCubicClosed31

/-! The actual original cubic M₃ and F₃ constructed from the already
closed four-term cubic obstruction and the same Koszul SDR projection t. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.KoszulChoice
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.Characteristic.K HigherReconstruction.Characteristic.K.Axis.Residual
open HigherReconstruction.BarCoderivation
open scoped Classical
variable {k I : Type} [Field k] [Fintype I] {b : I → P k I} (A : Retraction b)
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 145000

def koszulTransferM331 {p q r u v n : ℤ}
    (eu : p+q=u+1) (ev : q+r=v+1) (el : (u+1)+r=(n+1)+1) (er : p+(v+1)=(n+1)+1)
    (x : J I p → k) (y : J I q → k) (z : J I r → k) : J I (n+1) → k :=
  A.p (n+1) (koszulCubicDefect31 A eu ev el er x y z)

def koszulTransferF331 {p q r u v n : ℤ}
    (eu : p+q=u+1) (ev : q+r=v+1) (el : (u+1)+r=(n+1)+1) (er : p+(v+1)=(n+1)+1)
    (x : J I p → k) (y : J I q → k) (z : J I r → k) : (SideData.KoszulC b).X n :=
  -(A.t n (koszulCubicDefect31 A eu ev el er x y z))

theorem koszulTransfer_arityThree31 {p q r u v n : ℤ}
    (eu : p+q=u+1) (ev : q+r=v+1) (el : (u+1)+r=(n+1)+1) (er : p+(v+1)=(n+1)+1)
    (x : J I p → k) (y : J I q → k) (z : J I r → k) :
    (SideData.KoszulC b).d n (koszulTransferF331 A eu ev el er x y z) +
        koszulCubicDefect31 A eu ev el er x y z =
      A.s (n+1) (koszulTransferM331 A eu ev el er x y z) := by
  have h := A.deforms n (koszulCubicDefect31 A eu ev el er x y z)
  rw [koszulCubicDefect_closed31 A eu ev el er x y z,map_zero,add_zero] at h
  simp only [koszulTransferF331,koszulTransferM331,map_neg,h,neg_sub]
  abel

#print axioms koszulTransfer_arityThree31
end HigherReconstruction.ContactDescent.Small.KoszulChoice
