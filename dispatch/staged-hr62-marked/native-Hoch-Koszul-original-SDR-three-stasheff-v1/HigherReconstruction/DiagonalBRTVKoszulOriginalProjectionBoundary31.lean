import HigherReconstruction.DiagonalBRTVKoszulOriginalBinaryTransfer31

/-! Boundary absorption for the actual original Koszul dg product, using
only its real graded Leibniz law and the chosen SDR projection. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.KoszulChoice
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.Characteristic.K
open scoped Classical
variable {k I : Type} [Field k] [Fintype I] {b : I → P k I} (A : Retraction b)
local notation "X" => (SideData.KoszulC b)
local notation "E" => (HExt.model b false)
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 135000

theorem koszulProjection_leftBoundary31 {p q n : ℤ} (e : p+q=n)
    (z : X.X p) (y : J I q → k) :
    A.p (n+1) (E.m (show (p+1)+q=n+1 by omega) (X.d p z) (A.s q y)) = 0 := by
  have h := E.leibniz e z (A.s q y)
  rw [A.ds q y,map_zero,DiagonalEnriched.twist_zero,add_zero] at h
  rw [← h,A.pd]

theorem koszulProjection_rightBoundary31 {p q n : ℤ} (e : p+q=n)
    (x : J I p → k) (z : X.X q) :
    A.p (n+1) (E.m (show p+(q+1)=n+1 by omega) (A.s p x) (X.d q z)) = 0 := by
  have h := E.leibniz e (A.s p x) z
  rw [A.ds p x,map_zero,LinearMap.zero_apply,zero_add] at h
  have t := A.pd n (E.m e (A.s p x) z)
  rw [h] at t
  by_cases hp : p % 2 = 0
  · simpa only [DiagonalWeights.twist,if_pos hp] using t
  · simpa only [DiagonalWeights.twist,if_neg hp,map_neg,neg_eq_zero] using t

#print axioms koszulProjection_leftBoundary31
#print axioms koszulProjection_rightBoundary31
end HigherReconstruction.ContactDescent.Small.KoszulChoice
