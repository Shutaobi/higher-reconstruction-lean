import HigherReconstruction.DiagonalBRTVKoszulOriginalCubicTransfer31
import HigherReconstruction.DiagonalBRTVKoszulOriginalBinaryLinearity31
import HigherReconstruction.DiagonalBRTVKoszulOriginalBinaryUnits31
import HigherReconstruction.DiagonalBRTVKoszulOriginalTransferM2UnitRows31

/-! In the original left vacuum slot the signed front cut and the
left M₂ insertion are both the negative of the same native F₂.
Both remaining terms vanish by the actual binary unit law. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.KoszulChoice
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.Characteristic.K HigherReconstruction.Characteristic.K.Axis.Residual
open HigherReconstruction.BarCoderivation
open scoped Classical
variable {k I : Type} [Field k] [Fintype I] {b : I → P k I} (A : Retraction b)
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 125000

theorem originalCubicDefect_leftUnit31 {u r n : ℤ} (e : (u+1)+r=(n+1)+1)
    (y : J I (u+1) → k) (z : J I r → k) :
    koszulCubicDefect31 A (zero_add (u+1)) e e (zero_add ((n+1)+1))
      (Pi.single (vacuumColumn I) 1) y z = 0 := by
  let H := koszulTransferF231 A e y z
  have hNeg : koszulTransferF231 A e (-y) z = -H := by
    calc
      _ = koszulF2FirstLinear31 A e z (-y) := (koszulF2FirstLinear_read31 A e _ _).symm
      _ = _ := by rw [map_neg,koszulF2FirstLinear_read31]
  have s : koszulSign k (0-1) = (-1:k) := by
    unfold koszulSign
    rw [if_neg (by decide)]
  have front : koszulCubicFront31 A e (zero_add (n+1))
      (Pi.single (vacuumColumn I) 1) y z = -H := by
    rw [koszulCubicFront31,A.unit]
    have hp : (HExt.model b false).m (zero_add (n+1)) (HExt.model b false).u H = H :=
      ((HExt.model b false).unit H).1
    change koszulSign k (0-1) •
      (HExt.model b false).m (zero_add (n+1)) (HExt.model b false).u H = -H
    rw [hp,s,neg_one_smul]
  have rear : koszulCubicRear31 A (zero_add (u+1)) (show u+r=n+1 by omega)
      (Pi.single (vacuumColumn I) 1) y z = 0 := by
    rw [koszulCubicRear31,koszulTransferF2_leftUnit31 A u y,map_zero,LinearMap.zero_apply,smul_zero]
  rw [koszulCubicDefect31,front,rear,koszulCubicInnerLeft31,koszulCubicInnerRight31,
    originalTransferM2_leftUnit31,koszulTransferF2_leftUnit31 A (n+1),smul_zero,hNeg]
  abel

theorem originalTransferCubic_leftUnit31 {u r n : ℤ} (e : (u+1)+r=(n+1)+1)
    (y : J I (u+1) → k) (z : J I r → k) :
    koszulTransferF331 A (zero_add (u+1)) e e (zero_add ((n+1)+1))
      (Pi.single (vacuumColumn I) 1) y z = 0 ∧
    koszulTransferM331 A (zero_add (u+1)) e e (zero_add ((n+1)+1))
      (Pi.single (vacuumColumn I) 1) y z = 0 := by
  have h := originalCubicDefect_leftUnit31 A e y z
  constructor
  · rw [koszulTransferF331,h,map_zero,neg_zero]
  · rw [koszulTransferM331,h,map_zero]

#print axioms originalCubicDefect_leftUnit31
#print axioms originalTransferCubic_leftUnit31
end HigherReconstruction.ContactDescent.Small.KoszulChoice
end
