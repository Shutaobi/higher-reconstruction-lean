import HigherReconstruction.DiagonalBRTVKoszulOriginalVacuumM231
import HigherReconstruction.DiagonalBRTVKoszulOriginalBinaryLinearity31
import HigherReconstruction.DiagonalBRTVKoszulOriginalCubicTransfer31

/-! The true original first-slot vacuum cancels the first target cut
with the first source insertion. The other two terms vanish. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.KoszulChoice
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.Characteristic.K
open HigherReconstruction.BarCoderivation
open scoped Classical
variable {k I : Type} [Field k] [Fintype I] {b : I → P k I} (A : Retraction b)
set_option maxHeartbeats 1150000
set_option synthInstance.maxHeartbeats 145000

theorem koszulCubicDefect_leftVacuum31 {q r t : ℤ} (e : (q+1)+r=t+1)
    (y : J I (q+1) → k) (z : J I r → k) :
    koszulCubicDefect31 A (zero_add (q+1)) e e (zero_add (t+1))
      (koszulVacuumCoordinates31 k I) y z = 0 := by
  let u := koszulVacuumCoordinates31 k I
  have f : koszulCubicFront31 A e (zero_add t) u y z = -(koszulTransferF231 A e y z) := by
    rw [koszulCubicFront31,A.unit,((HExt.model b false).unit (koszulTransferF231 A e y z)).1,
      koszulLeftVacuum_sign31]
    simpa only [one_smul] using (neg_smul (1 : k) (koszulTransferF231 A e y z))
  have r₀ : koszulCubicRear31 A (zero_add (q+1)) (show q+r=t by omega) u y z = 0 := by
    rw [koszulCubicRear31,koszulTransferF2_leftUnit31 A q y,map_zero,LinearMap.zero_apply,smul_zero]
  have iL : koszulCubicInnerLeft31 A (zero_add (q+1)) e u y z = -(koszulTransferF231 A e y z) := by
    rw [koszulCubicInnerLeft31,koszulM2_leftVacuum31,
      ← koszulF2FirstLinear_read31 A e (-y) z,map_neg,koszulF2FirstLinear_read31]
  have iR : koszulCubicInnerRight31 A e (zero_add (t+1)) u y z = 0 := by
    rw [koszulCubicInnerRight31,koszulTransferF2_leftUnit31 A t,smul_zero]
  rw [koszulCubicDefect31,f,r₀,iL,iR]
  abel

theorem koszulF3_leftVacuum31 {q r n : ℤ} (e : (q+1)+r=(n+1)+1)
    (y : J I (q+1) → k) (z : J I r → k) :
    koszulTransferF331 A (zero_add (q+1)) e e (zero_add ((n+1)+1))
      (koszulVacuumCoordinates31 k I) y z = 0 := by
  rw [koszulTransferF331,koszulCubicDefect_leftVacuum31 A e y z,map_zero,neg_zero]

#print axioms koszulCubicDefect_leftVacuum31
#print axioms koszulF3_leftVacuum31
end HigherReconstruction.ContactDescent.Small.KoszulChoice
