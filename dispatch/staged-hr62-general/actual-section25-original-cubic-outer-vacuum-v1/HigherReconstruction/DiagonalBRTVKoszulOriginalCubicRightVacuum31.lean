import HigherReconstruction.DiagonalBRTVKoszulOriginalCubicTransfer31
import HigherReconstruction.DiagonalBRTVKoszulOriginalBinaryLinearity31
import HigherReconstruction.DiagonalBRTVKoszulOriginalBinaryUnits31
import HigherReconstruction.DiagonalBRTVKoszulOriginalTransferM2UnitRows31

/-! In the original right vacuum slot the rear product and the
right M₂ insertion have the same doubled suspended prefix on F₂.
Both other terms vanish by the original binary right unit law. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.KoszulChoice
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.Characteristic.K HigherReconstruction.Characteristic.K.Axis.Residual
open HigherReconstruction.BarCoderivation
open scoped Classical
variable {k I : Type} [Field k] [Fintype I] {b : I → P k I} (A : Retraction b)
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 125000

theorem originalCubicDefect_rightUnit31 {p v n : ℤ} (e : p+(v+1)=(n+1)+1)
    (x : J I p → k) (y : J I (v+1) → k) :
    koszulCubicDefect31 A e (add_zero (v+1)) (add_zero ((n+1)+1)) e
      x y (Pi.single (vacuumColumn I) 1) = 0 := by
  let c : k := koszulSign k ((v+1)-1)
  let H := koszulTransferF231 A e x y
  have hScale : koszulTransferF231 A e x (c • y) = c • H := by
    calc
      _ = koszulF2SecondLinear31 A e x (c • y) := (koszulF2SecondLinear_read31 A e _ _).symm
      _ = _ := by rw [map_smul,koszulF2SecondLinear_read31]
  have front : koszulCubicFront31 A (add_zero (v+1)) (show p+v=n+1 by omega)
      x y (Pi.single (vacuumColumn I) 1) = 0 := by
    rw [koszulCubicFront31,koszulTransferF2_rightUnit31 A v y,map_zero,smul_zero]
  have rear : koszulCubicRear31 A e (add_zero (n+1))
      x y (Pi.single (vacuumColumn I) 1) =
      koszulSign k ((p-1)+((v+1)-1)) • H := by
    rw [koszulCubicRear31,A.unit]
    have hp : (HExt.model b false).m (add_zero (n+1)) H (HExt.model b false).u = H :=
      ((HExt.model b false).unit H).2
    change koszulSign k ((p-1)+((v+1)-1)) •
      (HExt.model b false).m (add_zero (n+1)) H (HExt.model b false).u =
        koszulSign k ((p-1)+((v+1)-1)) • H
    rw [hp]
  rw [koszulCubicDefect31,front,rear,koszulCubicInnerLeft31,koszulCubicInnerRight31,
    koszulTransferF2_rightUnit31 A (n+1),originalTransferM2_rightUnit31]
  change 0 + koszulSign k ((p-1)+((v+1)-1)) • H - 0 -
    koszulSign k (p-1) • koszulTransferF231 A e x (c • y) = 0
  rw [hScale,smul_smul]
  change 0 + koszulSign k ((p-1)+((v+1)-1)) • H - 0 -
    (koszulSign k (p-1)*koszulSign k ((v+1)-1)) • H = 0
  rw [koszulCubicPrefixAdd31 (k:=k) (p-1) ((v+1)-1)]
  abel

theorem originalTransferCubic_rightUnit31 {p v n : ℤ} (e : p+(v+1)=(n+1)+1)
    (x : J I p → k) (y : J I (v+1) → k) :
    koszulTransferF331 A e (add_zero (v+1)) (add_zero ((n+1)+1)) e
      x y (Pi.single (vacuumColumn I) 1) = 0 ∧
    koszulTransferM331 A e (add_zero (v+1)) (add_zero ((n+1)+1)) e
      x y (Pi.single (vacuumColumn I) 1) = 0 := by
  have h := originalCubicDefect_rightUnit31 A e x y
  constructor
  · rw [koszulTransferF331,h,map_zero,neg_zero]
  · rw [koszulTransferM331,h,map_zero]

#print axioms originalCubicDefect_rightUnit31
#print axioms originalTransferCubic_rightUnit31
end HigherReconstruction.ContactDescent.Small.KoszulChoice
end
