import HigherReconstruction.DiagonalBRTVKoszulOriginalBinaryUnits31

/-! Multiplication by the actual original vacuum coordinate has the
frozen signed unit law, not an abstract choice of a unit. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.KoszulChoice
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.Characteristic.K
open HigherReconstruction.BarCoderivation
open scoped Classical
variable {k I : Type} [Field k] [Fintype I] {b : I → P k I} (A : Retraction b)
set_option maxHeartbeats 1150000
set_option synthInstance.maxHeartbeats 145000

abbrev koszulVacuumCoordinates31 (k I : Type) [Field k] [Fintype I] : J I 0 → k :=
  Pi.single (vacuumColumn I) 1

theorem koszulLeftVacuum_sign31 : koszulSign k (0-1) = (-1 : k) := by
  norm_num [koszulSign]

theorem koszulM2_leftVacuum31 (n : ℤ) (y : J I n → k) :
    koszulTransferM231 A (zero_add n) (koszulVacuumCoordinates31 k I) y = -y := by
  have h : koszulLiftProduct31 A (zero_add n) (koszulVacuumCoordinates31 k I) y = A.s n y := by
    rw [koszulLiftProduct31,A.unit]
    exact ((HExt.model b false).unit (A.s n y)).1
  rw [koszulTransferM231,koszulSignedLiftProduct31,h,map_smul,A.ps,koszulLeftVacuum_sign31]
  simpa only [one_smul] using (neg_smul (1 : k) y)

theorem koszulM2_rightVacuum31 (n : ℤ) (x : J I n → k) :
    koszulTransferM231 A (add_zero n) x (koszulVacuumCoordinates31 k I) = koszulSign k (n-1) • x := by
  have h : koszulLiftProduct31 A (add_zero n) x (koszulVacuumCoordinates31 k I) = A.s n x := by
    rw [koszulLiftProduct31,A.unit]
    exact ((HExt.model b false).unit (A.s n x)).2
  rw [koszulTransferM231,koszulSignedLiftProduct31,h,map_smul,A.ps]

#print axioms koszulM2_leftVacuum31
#print axioms koszulM2_rightVacuum31
end HigherReconstruction.ContactDescent.Small.KoszulChoice
