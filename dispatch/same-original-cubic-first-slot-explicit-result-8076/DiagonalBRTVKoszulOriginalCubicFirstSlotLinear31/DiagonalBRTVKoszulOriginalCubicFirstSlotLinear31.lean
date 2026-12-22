import HigherReconstruction.DiagonalBRTVKoszulOriginalCubicTransfer31
import HigherReconstruction.DiagonalBRTVKoszulOriginalProjectedM2Linearity31

/-! A varying first slot in the actual F₃, with all four original
defect terms still in place. This is the linearity needed by the
actual left M₂ insertion in the four-letter word equation. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.KoszulChoice
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.Characteristic.K HigherReconstruction.Characteristic.K.Axis.Residual
open HigherReconstruction.BarCoderivation
open scoped Classical
variable {k I : Type} [Field k] [Fintype I] {b : I → P k I} (A : Retraction b)
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 120000

def originalTransferF3FirstLinear31 {p q r u v n : ℤ}
    (eu : p+q=u+1) (ev : q+r=v+1)
    (el : (u+1)+r=(n+1)+1) (er : p+(v+1)=(n+1)+1)
    (y : J I q → k) (z : J I r → k) :
    (J I p → k) →ₗ[k] (SideData.KoszulC b).X n :=
  let ep : p+v=n+1 := by omega
  let eq : u+r=n+1 := by omega
  let front := (koszulSign k (p-1) •
    ((HExt.model b false).m ep).flip (koszulTransferF231 A ev y z)).comp (A.s p)
  let rear := (koszulSign k ((p-1)+(q-1)) •
    ((HExt.model b false).m eq).flip (A.s r z)).comp (koszulF2FirstLinear31 A eu y)
  let left := (koszulF2FirstLinear31 A el z).comp (originalTransferM2FirstLinear31 A eu y)
  let right := koszulSign k (p-1) •
    koszulF2FirstLinear31 A er (koszulTransferM231 A ev y z)
  show (J I p → k) →ₗ[k] (SideData.KoszulC b).X n from
    -((A.t n).comp (front + rear - left - right))

theorem originalTransferF3FirstLinear_read31 {p q r u v n : ℤ}
    (eu : p+q=u+1) (ev : q+r=v+1)
    (el : (u+1)+r=(n+1)+1) (er : p+(v+1)=(n+1)+1)
    (x : J I p → k) (y : J I q → k) (z : J I r → k) :
    originalTransferF3FirstLinear31 A eu ev el er y z x =
      koszulTransferF331 A eu ev el er x y z := rfl

#print axioms originalTransferF3FirstLinear_read31
end HigherReconstruction.ContactDescent.Small.KoszulChoice
end
