import HigherReconstruction.DiagonalBRTVKoszulOriginalBinaryTransfer31

/-! The two actually chosen binary F₂ rows are linear in the original
coordinate of either input, on the same native chain complexes. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.KoszulChoice
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.Characteristic.K HigherReconstruction.Characteristic.K.Axis.Residual
open HigherReconstruction.BarTriangular HigherReconstruction.BarVariation HigherReconstruction.BarCoderivation
open scoped BigOperators Classical
variable {k I : Type} [Field k] [Fintype I] {b : I → P k I} (A : Retraction b)
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 135000

def koszulF2FirstLinear31 {p q n : ℤ} (e : p+q=n+1) (y : J I q → k) :
    (J I p → k) →ₗ[k] (SideData.KoszulC b).X n :=
  -((A.t n).comp ((koszulSign k (p-1) •
    ((HExt.model b false).m e).flip (A.s q y)).comp (A.s p)))

def koszulF2SecondLinear31 {p q n : ℤ} (e : p+q=n+1) (x : J I p → k) :
    (J I q → k) →ₗ[k] (SideData.KoszulC b).X n :=
  -((A.t n).comp ((koszulSign k (p-1) •
    (HExt.model b false).m e (A.s p x)).comp (A.s q)))

theorem koszulF2FirstLinear_read31 {p q n : ℤ} (e : p+q=n+1)
    (x : J I p → k) (y : J I q → k) :
    koszulF2FirstLinear31 A e y x = koszulTransferF231 A e x y := rfl

theorem koszulF2SecondLinear_read31 {p q n : ℤ} (e : p+q=n+1)
    (x : J I p → k) (y : J I q → k) :
    koszulF2SecondLinear31 A e x y = koszulTransferF231 A e x y := rfl

#print axioms koszulF2FirstLinear_read31
#print axioms koszulF2SecondLinear_read31
end HigherReconstruction.ContactDescent.Small.KoszulChoice
