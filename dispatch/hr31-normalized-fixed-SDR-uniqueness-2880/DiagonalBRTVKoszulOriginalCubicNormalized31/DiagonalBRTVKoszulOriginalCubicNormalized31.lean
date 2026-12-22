import HigherReconstruction.DiagonalBRTVKoszulOriginalNormalizedSolution31
import HigherReconstruction.DiagonalBRTVKoszulOriginalCubicTransfer31

/-! The actual cubic pair is the unique normalized solution of the same
literal cubic obstruction equation on the chosen original Koszul SDR. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.KoszulChoice
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.Characteristic.K
open scoped Classical
variable {k I : Type} [Field k] [Fintype I] {b : I → P k I} (A : Retraction b)
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 135000

theorem koszulCubicNormalized31 {p q r u v n : ℤ}
    (eu : p+q=u+1) (ev : q+r=v+1)
    (el : (u+1)+r=((n+1)+1)+1) (er : p+(v+1)=((n+1)+1)+1)
    (x : J I p → k) (y : J I q → k) (z : J I r → k) :
    A.p (n+1) (koszulTransferF331 A eu ev el er x y z) = 0 ∧
      A.t n (koszulTransferF331 A eu ev el er x y z) = 0 := by
  constructor
  · rw [koszulTransferF331,map_neg,A.pt,neg_zero]
  · rw [koszulTransferF331,map_neg,A.tt,neg_zero]

theorem koszulCubicNormalized_forced31 {p q r u v n : ℤ}
    (eu : p+q=u+1) (ev : q+r=v+1)
    (el : (u+1)+r=((n+1)+1)+1) (er : p+(v+1)=((n+1)+1)+1)
    (x : J I p → k) (y : J I q → k) (z : J I r → k)
    (F : (SideData.KoszulC b).X (n+1)) (M : J I ((n+1)+1) → k)
    (h : (SideData.KoszulC b).d (n+1) F + koszulCubicDefect31 A eu ev el er x y z = A.s ((n+1)+1) M)
    (hp : A.p (n+1) F = 0) (ht : A.t n F = 0) :
    M = koszulTransferM331 A eu ev el er x y z ∧ F = koszulTransferF331 A eu ev el er x y z :=
  koszulNormalizedSolution31 A n _ F M h hp ht

#print axioms koszulCubicNormalized31
#print axioms koszulCubicNormalized_forced31
end HigherReconstruction.ContactDescent.Small.KoszulChoice
