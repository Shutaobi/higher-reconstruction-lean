import HigherReconstruction.DiagonalBRTVKoszulOriginalProjectionBoundary31

/-! Replacing a closed factor by the actual same projection/section
representative does not change the projected Koszul product. -/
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

theorem koszulProjection_leftCycle31 {p q n : ℤ} (e : p+q=n)
    (z : X.X (p+1)) (hz : X.d (p+1) z = 0) (y : J I q → k) :
    A.p (n+1) (E.m (show (p+1)+q=n+1 by omega)
      (A.s (p+1) (A.p (p+1) z)) (A.s q y)) =
    A.p (n+1) (E.m (show (p+1)+q=n+1 by omega) z (A.s q y)) := by
  let L : X.X (p+1) →ₗ[k] (J I (n+1) → k) :=
    (A.p (n+1)).comp ((E.m (show (p+1)+q=n+1 by omega)).flip (A.s q y))
  have hh := A.deforms p z
  rw [hz,map_zero,add_zero] at hh
  have h := congrArg (⇑L) hh
  have z₀ : L (X.d p (A.t p z)) = 0 :=
    koszulProjection_leftBoundary31 A e (A.t p z) y
  rw [map_sub,z₀] at h
  exact (sub_eq_zero.mp h.symm).symm

theorem koszulProjection_rightCycle31 {p q n : ℤ} (e : p+q=n)
    (x : J I p → k) (z : X.X (q+1)) (hz : X.d (q+1) z = 0) :
    A.p (n+1) (E.m (show p+(q+1)=n+1 by omega)
      (A.s p x) (A.s (q+1) (A.p (q+1) z))) =
    A.p (n+1) (E.m (show p+(q+1)=n+1 by omega) (A.s p x) z) := by
  let R : X.X (q+1) →ₗ[k] (J I (n+1) → k) :=
    (A.p (n+1)).comp (E.m (show p+(q+1)=n+1 by omega) (A.s p x))
  have hh := A.deforms q z
  rw [hz,map_zero,add_zero] at hh
  have h := congrArg (⇑R) hh
  have z₀ : R (X.d q (A.t q z)) = 0 :=
    koszulProjection_rightBoundary31 A e x (A.t q z)
  rw [map_sub,z₀] at h
  exact (sub_eq_zero.mp h.symm).symm

#print axioms koszulProjection_leftCycle31
#print axioms koszulProjection_rightCycle31
end HigherReconstruction.ContactDescent.Small.KoszulChoice
