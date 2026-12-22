import HigherReconstruction.DiagonalBRTVKoszulOriginalBinaryUnits31

/-! The original m₂ on the actual vacuum is the signed unit action.
This is obtained from the same A.s/unit and A.p/A.s, not from
an already formed minimal model. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.KoszulChoice
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.Characteristic.K
open HigherReconstruction.BarCoderivation
open scoped Classical
variable {k I : Type} [Field k] [Fintype I] {b : I → P k I} (A : Retraction b)
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 90000

theorem originalTransferM2_leftUnit31 (n : ℤ) (y : J I n → k) :
    koszulTransferM231 A (zero_add n) (Pi.single (vacuumColumn I) 1) y = -y := by
  have h : koszulLiftProduct31 A (zero_add n) (Pi.single (vacuumColumn I) 1) y =
      A.s n y := by
    rw [koszulLiftProduct31,A.unit]
    exact ((HExt.model b false).unit (A.s n y)).1
  have s : koszulSign k (0-1) = (-1:k) := by
    unfold koszulSign
    rw [if_neg (by decide)]
  rw [koszulTransferM231,koszulSignedLiftProduct31,h,map_smul,A.ps,s,neg_one_smul]

theorem originalTransferM2_rightUnit31 (n : ℤ) (x : J I n → k) :
    koszulTransferM231 A (add_zero n) x (Pi.single (vacuumColumn I) 1) =
      koszulSign k (n-1) • x := by
  have h : koszulLiftProduct31 A (add_zero n) x (Pi.single (vacuumColumn I) 1) =
      A.s n x := by
    rw [koszulLiftProduct31,A.unit]
    exact ((HExt.model b false).unit (A.s n x)).2
  rw [koszulTransferM231,koszulSignedLiftProduct31,h,map_smul,A.ps]

#print axioms originalTransferM2_leftUnit31
#print axioms originalTransferM2_rightUnit31
end HigherReconstruction.ContactDescent.Small.KoszulChoice
end
