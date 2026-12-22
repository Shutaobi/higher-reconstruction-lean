import HigherReconstruction.DiagonalBRTVKoszulOriginalVacuumM231
import HigherReconstruction.DiagonalBRTVKoszulOriginalBinaryLinearity31
import HigherReconstruction.DiagonalBRTVKoszulOriginalCubicTransfer31

/-! The actual original central vacuum kills both target cuts; the
two source insertions are opposite because of the original signs. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.KoszulChoice
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.Characteristic.K
open HigherReconstruction.BarCoderivation
open scoped Classical
variable {k I : Type} [Field k] [Fintype I] {b : I → P k I} (A : Retraction b)
set_option maxHeartbeats 1150000
set_option synthInstance.maxHeartbeats 145000

theorem koszulCubicDefect_middleVacuum31 {p r t : ℤ} (e : (p+1)+(r+1)=t+1)
    (x : J I (p+1) → k) (z : J I (r+1) → k) :
    koszulCubicDefect31 A (add_zero (p+1)) (zero_add (r+1)) e e
      x (koszulVacuumCoordinates31 k I) z = 0 := by
  let u := koszulVacuumCoordinates31 k I
  let a := koszulSign k ((p+1)-1)
  have f : koszulCubicFront31 A (zero_add (r+1)) (show (p+1)+r=t by omega) x u z = 0 := by
    rw [koszulCubicFront31,koszulTransferF2_leftUnit31 A r z,map_zero,smul_zero]
  have r₀ : koszulCubicRear31 A (add_zero (p+1)) (show p+(r+1)=t by omega) x u z = 0 := by
    rw [koszulCubicRear31,koszulTransferF2_rightUnit31 A p x,map_zero,LinearMap.zero_apply,smul_zero]
  have iL : koszulCubicInnerLeft31 A (add_zero (p+1)) e x u z =
      a • koszulTransferF231 A e x z := by
    rw [koszulCubicInnerLeft31,koszulM2_rightVacuum31]
    change koszulTransferF231 A e (a • x) z = _
    rw [← koszulF2FirstLinear_read31 A e (a • x) z,map_smul,koszulF2FirstLinear_read31]
  have iR : koszulCubicInnerRight31 A (zero_add (r+1)) e x u z =
      -(a • koszulTransferF231 A e x z) := by
    rw [koszulCubicInnerRight31,koszulM2_leftVacuum31,
      ← koszulF2SecondLinear_read31 A e x (-z),map_neg,koszulF2SecondLinear_read31,smul_neg]
  rw [koszulCubicDefect31,f,r₀,iL,iR]
  abel

theorem koszulF3_middleVacuum31 {p r n : ℤ} (e : (p+1)+(r+1)=(n+1)+1)
    (x : J I (p+1) → k) (z : J I (r+1) → k) :
    koszulTransferF331 A (add_zero (p+1)) (zero_add (r+1)) e e
      x (koszulVacuumCoordinates31 k I) z = 0 := by
  rw [koszulTransferF331,koszulCubicDefect_middleVacuum31 A e x z,map_zero,neg_zero]

#print axioms koszulCubicDefect_middleVacuum31
#print axioms koszulF3_middleVacuum31
end HigherReconstruction.ContactDescent.Small.KoszulChoice
