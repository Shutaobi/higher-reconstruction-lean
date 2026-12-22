import HigherReconstruction.DiagonalBRTVKoszulOriginalCubicTransfer31
import HigherReconstruction.DiagonalBRTVKoszulOriginalBinaryLinearity31
import HigherReconstruction.DiagonalBRTVKoszulOriginalBinaryUnits31
import HigherReconstruction.DiagonalBRTVKoszulOriginalTransferM2UnitRows31

/-! The original middle vacuum slot in the actual cubic transfer.
The exterior cuts vanish, and the remaining two source terms cancel
with the same suspended prefix. No higher relation is used. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.KoszulChoice
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.Characteristic.K HigherReconstruction.Characteristic.K.Axis.Residual
open HigherReconstruction.BarCoderivation
open scoped Classical
variable {k I : Type} [Field k] [Fintype I] {b : I → P k I} (A : Retraction b)
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 125000

theorem originalCubicDefect_middleUnit31 {u v n : ℤ}
    (e : (u+1)+(v+1)=(n+1)+1) (x : J I (u+1) → k) (z : J I (v+1) → k) :
    koszulCubicDefect31 A (add_zero (u+1)) (zero_add (v+1)) e e
      x (Pi.single (vacuumColumn I) 1) z = 0 := by
  let c : k := koszulSign k ((u+1)-1)
  let H := koszulTransferF231 A e x z
  have hL : koszulTransferF231 A e (c • x) z = c • H := by
    calc
      _ = koszulF2FirstLinear31 A e z (c • x) := (koszulF2FirstLinear_read31 A e _ _).symm
      _ = _ := by rw [map_smul,koszulF2FirstLinear_read31]
  have hR : koszulTransferF231 A e x (-z) = -H := by
    calc
      _ = koszulF2SecondLinear31 A e x (-z) := (koszulF2SecondLinear_read31 A e _ _).symm
      _ = _ := by rw [map_neg,koszulF2SecondLinear_read31]
  have fL : koszulCubicFront31 A (zero_add (v+1)) (show (u+1)+v=n+1 by omega)
      x (Pi.single (vacuumColumn I) 1) z = 0 := by
    rw [koszulCubicFront31,koszulTransferF2_leftUnit31 A v z,map_zero,smul_zero]
  have fR : koszulCubicRear31 A (add_zero (u+1)) (show u+(v+1)=n+1 by omega)
      x (Pi.single (vacuumColumn I) 1) z = 0 := by
    rw [koszulCubicRear31,koszulTransferF2_rightUnit31 A u x,map_zero,
      LinearMap.zero_apply,smul_zero]
  rw [koszulCubicDefect31,fL,fR,koszulCubicInnerLeft31,koszulCubicInnerRight31,
    originalTransferM2_rightUnit31,originalTransferM2_leftUnit31]
  change 0 + 0 - koszulTransferF231 A e (c • x) z -
    c • koszulTransferF231 A e x (-z) = 0
  rw [hL,hR,smul_neg]
  abel

theorem originalTransferCubic_middleUnit31 {u v n : ℤ}
    (e : (u+1)+(v+1)=(n+1)+1) (x : J I (u+1) → k) (z : J I (v+1) → k) :
    koszulTransferF331 A (add_zero (u+1)) (zero_add (v+1)) e e
      x (Pi.single (vacuumColumn I) 1) z = 0 ∧
    koszulTransferM331 A (add_zero (u+1)) (zero_add (v+1)) e e
      x (Pi.single (vacuumColumn I) 1) z = 0 := by
  have h := originalCubicDefect_middleUnit31 A e x z
  constructor
  · rw [koszulTransferF331,h,map_zero,neg_zero]
  · rw [koszulTransferM331,h,map_zero]

#print axioms originalCubicDefect_middleUnit31
#print axioms originalTransferCubic_middleUnit31
end HigherReconstruction.ContactDescent.Small.KoszulChoice
end
