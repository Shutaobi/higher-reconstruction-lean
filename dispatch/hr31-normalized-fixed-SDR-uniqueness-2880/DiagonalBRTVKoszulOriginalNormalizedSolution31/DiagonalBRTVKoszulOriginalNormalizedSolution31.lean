import HigherReconstruction.DiagonalBRTVKoszulOriginalBinaryTransfer31

/-! For the exact given Koszul SDR, the fixed-obstruction transfer equation
has at most one normalized solution. This explicitly states the
normalization; it is not a claim about arbitrary A∞ gauge choices. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.KoszulChoice
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.Characteristic.K
open scoped Classical
variable {k I : Type} [Field k] [Fintype I] {b : I → P k I} (A : Retraction b)
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 135000

theorem koszulNormalizedSolution31 (n : ℤ)
    (B : (SideData.KoszulC b).X ((n+1)+1))
    (F : (SideData.KoszulC b).X (n+1)) (M : J I ((n+1)+1) → k)
    (h : (SideData.KoszulC b).d (n+1) F + B = A.s ((n+1)+1) M)
    (hp : A.p (n+1) F = 0) (ht : A.t n F = 0) :
    M = A.p ((n+1)+1) B ∧ F = -(A.t (n+1) B) := by
  have q := congrArg (⇑(A.p ((n+1)+1))) h
  rw [map_add,A.pd,zero_add,A.ps] at q
  have f := A.deforms n F
  rw [ht,map_zero,zero_add,hp,map_zero,sub_zero] at f
  have t := congrArg (⇑(A.t (n+1))) h
  rw [map_add,f,A.ts] at t
  have t' := congrArg (fun z : (SideData.KoszulC b).X (n+1) => z - A.t (n+1) B) t
  exact ⟨q.symm, by simpa only [add_sub_cancel_right,zero_sub] using t'⟩

theorem koszulBinaryNormalized31 {p q n : ℤ} (e : p+q=(n+1)+1)
    (x : J I p → k) (y : J I q → k) :
    A.p (n+1) (koszulTransferF231 A e x y) = 0 ∧
      A.t n (koszulTransferF231 A e x y) = 0 := by
  constructor
  · rw [koszulTransferF231,map_neg,A.pt,neg_zero]
  · rw [koszulTransferF231,map_neg,A.tt,neg_zero]

theorem koszulBinaryNormalized_forced31 {p q n : ℤ} (e : p+q=(n+1)+1)
    (x : J I p → k) (y : J I q → k)
    (F : (SideData.KoszulC b).X (n+1)) (M : J I ((n+1)+1) → k)
    (h : (SideData.KoszulC b).d (n+1) F + koszulSignedLiftProduct31 A e x y = A.s ((n+1)+1) M)
    (hp : A.p (n+1) F = 0) (ht : A.t n F = 0) :
    M = koszulTransferM231 A e x y ∧ F = koszulTransferF231 A e x y :=
  koszulNormalizedSolution31 A n _ F M h hp ht

#print axioms koszulNormalizedSolution31
#print axioms koszulBinaryNormalized31
#print axioms koszulBinaryNormalized_forced31
end HigherReconstruction.ContactDescent.Small.KoszulChoice
