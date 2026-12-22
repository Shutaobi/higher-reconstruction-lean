import HigherReconstruction.DiagonalBRTVKoszulOriginalBinaryLinearity31

/-! The actual projected M₂ is linear on either fixed degree slot,
by the same bilinear native product and the same projection A.p. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.KoszulChoice
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.Characteristic.K
open HigherReconstruction.BarCoderivation
open scoped Classical
variable {k I : Type} [Field k] [Fintype I] {b : I → P k I} (A : Retraction b)
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 95000

def originalTransferM2FirstLinear31 {p q n : ℤ} (e : p+q=n) (y : J I q → k) :
    (J I p → k) →ₗ[k] (J I n → k) :=
  (A.p n).comp ((koszulSign k (p-1) •
    ((HExt.model b false).m e).flip (A.s q y)).comp (A.s p))

def originalTransferM2SecondLinear31 {p q n : ℤ} (e : p+q=n) (x : J I p → k) :
    (J I q → k) →ₗ[k] (J I n → k) :=
  (A.p n).comp ((koszulSign k (p-1) •
    (HExt.model b false).m e (A.s p x)).comp (A.s q))

theorem originalTransferM2FirstLinear_read31 {p q n : ℤ} (e : p+q=n)
    (x : J I p → k) (y : J I q → k) :
    originalTransferM2FirstLinear31 A e y x = koszulTransferM231 A e x y := rfl

theorem originalTransferM2SecondLinear_read31 {p q n : ℤ} (e : p+q=n)
    (x : J I p → k) (y : J I q → k) :
    originalTransferM2SecondLinear31 A e x y = koszulTransferM231 A e x y := rfl

#print axioms originalTransferM2FirstLinear_read31
#print axioms originalTransferM2SecondLinear_read31
end HigherReconstruction.ContactDescent.Small.KoszulChoice
end
