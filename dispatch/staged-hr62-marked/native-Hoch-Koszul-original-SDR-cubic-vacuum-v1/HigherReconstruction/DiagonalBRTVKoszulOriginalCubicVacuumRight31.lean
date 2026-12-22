import HigherReconstruction.DiagonalBRTVKoszulOriginalVacuumM231
import HigherReconstruction.DiagonalBRTVKoszulOriginalBinaryLinearity31
import HigherReconstruction.DiagonalBRTVKoszulOriginalCubicTransfer31

/-! The actual original last-slot vacuum cancels the second target cut
with the second source insertion, retaining the genuine prefix sign. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.KoszulChoice
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.Characteristic.K
open HigherReconstruction.BarCoderivation
open scoped Classical
variable {k I : Type} [Field k] [Fintype I] {b : I → P k I} (A : Retraction b)
set_option maxHeartbeats 1150000
set_option synthInstance.maxHeartbeats 145000

theorem koszulCubicDefect_rightVacuum31 {p q t : ℤ} (e : p+(q+1)=t+1)
    (x : J I p → k) (y : J I (q+1) → k) :
    koszulCubicDefect31 A e (add_zero (q+1)) (add_zero (t+1)) e
      x y (koszulVacuumCoordinates31 k I) = 0 := by
  let u := koszulVacuumCoordinates31 k I
  let a := koszulSign k (p-1)
  let c := koszulSign k ((q+1)-1)
  have f : koszulCubicFront31 A (add_zero (q+1)) (show p+q=t by omega) x y u = 0 := by
    rw [koszulCubicFront31,koszulTransferF2_rightUnit31 A q y,map_zero,smul_zero]
  have r₀ : koszulCubicRear31 A e (add_zero t) x y u =
      (a*c) • koszulTransferF231 A e x y := by
    rw [koszulCubicRear31,A.unit,((HExt.model b false).unit (koszulTransferF231 A e x y)).2,
      koszulCubicPrefixAdd31]
  have iL : koszulCubicInnerLeft31 A e (add_zero (t+1)) x y u = 0 := by
    rw [koszulCubicInnerLeft31,koszulTransferF2_rightUnit31 A t]
  have iR : koszulCubicInnerRight31 A (add_zero (q+1)) e x y u =
      (a*c) • koszulTransferF231 A e x y := by
    rw [koszulCubicInnerRight31,koszulM2_rightVacuum31]
    change a • koszulTransferF231 A e x (c • y) = _
    rw [← koszulF2SecondLinear_read31 A e x (c • y),map_smul,
      koszulF2SecondLinear_read31,smul_smul]
  rw [koszulCubicDefect31,f,r₀,iL,iR]
  abel

theorem koszulF3_rightVacuum31 {p q n : ℤ} (e : p+(q+1)=(n+1)+1)
    (x : J I p → k) (y : J I (q+1) → k) :
    koszulTransferF331 A e (add_zero (q+1)) (add_zero ((n+1)+1)) e
      x y (koszulVacuumCoordinates31 k I) = 0 := by
  rw [koszulTransferF331,koszulCubicDefect_rightVacuum31 A e x y,map_zero,neg_zero]

#print axioms koszulCubicDefect_rightVacuum31
#print axioms koszulF3_rightVacuum31
end HigherReconstruction.ContactDescent.Small.KoszulChoice
