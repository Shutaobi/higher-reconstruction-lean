import HigherReconstruction.DiagonalBRTVKoszulOriginalBinaryTransfer31

/-! Normalization of the actual arity-two Taylor row at the one true
Koszul vacuum unit on either input. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.KoszulChoice
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.Characteristic.K
open scoped Classical
variable {k I : Type} [Field k] [Fintype I] {b : I → P k I}
  (A : Retraction b)
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 115000

theorem koszulTransferF2_leftUnit31 (n : ℤ) (y : J I (n+1) → k) :
    koszulTransferF231 A (zero_add (n+1)) (Pi.single (vacuumColumn I) 1) y = 0 := by
  have product :
      koszulLiftProduct31 A (zero_add (n+1)) (Pi.single (vacuumColumn I) 1) y =
        A.s (n+1) y := by
    rw [koszulLiftProduct31,A.unit]
    exact ((HExt.model b false).unit (A.s (n+1) y)).1
  simp only [koszulTransferF231,koszulSignedLiftProduct31,product,map_smul,A.ts,smul_zero,neg_zero]

theorem koszulTransferF2_rightUnit31 (n : ℤ) (x : J I (n+1) → k) :
    koszulTransferF231 A (add_zero (n+1)) x (Pi.single (vacuumColumn I) 1) = 0 := by
  have product :
      koszulLiftProduct31 A (add_zero (n+1)) x (Pi.single (vacuumColumn I) 1) =
        A.s (n+1) x := by
    rw [koszulLiftProduct31,A.unit]
    exact ((HExt.model b false).unit (A.s (n+1) x)).2
  simp only [koszulTransferF231,koszulSignedLiftProduct31,product,map_smul,A.ts,smul_zero,neg_zero]

#print axioms koszulTransferF2_leftUnit31
#print axioms koszulTransferF2_rightUnit31
end HigherReconstruction.ContactDescent.Small.KoszulChoice
