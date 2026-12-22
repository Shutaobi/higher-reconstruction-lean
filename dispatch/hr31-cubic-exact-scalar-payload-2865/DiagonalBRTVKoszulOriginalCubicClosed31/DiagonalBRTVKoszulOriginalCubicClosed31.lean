import HigherReconstruction.DiagonalBRTVKoszulOriginalCubicExterior31
import HigherReconstruction.DiagonalBRTVKoszulOriginalCubicInterior31
import HigherReconstruction.DiagonalBRTVKoszulOriginalSignedStasheff31

/-! Closedness of the actual four-term cubic obstruction in the original
Koszul point. The two products use the same A, and the two strict
cancellations are the actual m₂ Stasheff identity and associativity. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.KoszulChoice
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.Characteristic.K HigherReconstruction.Characteristic.K.Axis.Residual
open HigherReconstruction.BarCoderivation
open scoped Classical
variable {k I : Type} [Field k] [Fintype I] {b : I → P k I} (A : Retraction b)
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 145000

def koszulCubicDefect31 {p q r u v t : ℤ}
    (eu : p+q=u+1) (ev : q+r=v+1) (el : (u+1)+r=t+1) (er : p+(v+1)=t+1)
    (x : J I p → k) (y : J I q → k) (z : J I r → k) : (SideData.KoszulC b).X t :=
  koszulCubicFront31 A ev (show p+v=t by omega) x y z +
    koszulCubicRear31 A eu (show u+r=t by omega) x y z -
    koszulCubicInnerLeft31 A eu el x y z - koszulCubicInnerRight31 A ev er x y z

theorem koszulCubicDefect_closed31 {p q r u v t : ℤ}
    (eu : p+q=u+1) (ev : q+r=v+1) (el : (u+1)+r=t+1) (er : p+(v+1)=t+1)
    (x : J I p → k) (y : J I q → k) (z : J I r → k) :
    (SideData.KoszulC b).d t (koszulCubicDefect31 A eu ev el er x y z) = 0 := by
  apply into_inj b false (t+1)
  simp only [koszulCubicDefect31,map_zero,map_add,map_sub,
    koszulCubicFront_diff31,koszulCubicRear_diff31,koszulCubicInnerLeft_diff31,
    koszulCubicInnerRight_diff31,Square.associative]
  let L : (J I (t+1) → k) →ₗ[k] Square.Flat k I := (into b false (t+1)).comp (A.s (t+1))
  have h := congrArg (⇑L) (koszulTransferM2_stasheffThree31 A eu ev el er x y z)
  simp only [L,LinearMap.comp_apply,map_add,map_smul,map_zero] at h
  calc
    _ = -(into b false (t+1) (A.s (t+1) (koszulTransferM231 A el (koszulTransferM231 A eu x y) z)) +
      koszulSign k (p-1) •
      into b false (t+1) (A.s (t+1) (koszulTransferM231 A er x (koszulTransferM231 A ev y z)))) := by abel
    _ = 0 := by rw [h,neg_zero]

#print axioms koszulCubicDefect_closed31
end HigherReconstruction.ContactDescent.Small.KoszulChoice
