import HigherReconstruction.DiagonalBRTVKoszulOriginalCubicTransfer31
import HigherReconstruction.DiagonalBRTVKoszulOriginalProjectedM2Linearity31

/-! Exact same native cubic defect, linear on one fixed degree slot.
The two actual coefficient maps use one B₃, then -t or p as in the
original transfer. No word relation or source square is assumed. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.KoszulChoice
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.Characteristic.K HigherReconstruction.Characteristic.K.Axis.Residual
open HigherReconstruction.BarCoderivation
open scoped Classical
variable {k I : Type} [Field k] [Fintype I] {b : I → P k I} (A : Retraction b)
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 120000

def originalCubicDefectThirdLinear31 {p q r u v n : ℤ}
    (eu : p+q=u+1) (ev : q+r=v+1)
    (el : (u+1)+r=(n+1)+1) (er : p+(v+1)=(n+1)+1)
    (x : J I p → k) (y : J I q → k) :
    (J I r → k) →ₗ[k] (SideData.KoszulC b).X (n+1) :=
  let ep : p+v=n+1 := by omega
  let eq : u+r=n+1 := by omega
  let front := (koszulSign k (p-1) •
    (HExt.model b false).m ep (A.s p x)).comp (koszulF2SecondLinear31 A ev y)
  let rear := (koszulSign k ((p-1)+(q-1)) •
    (HExt.model b false).m eq (koszulTransferF231 A eu x y)).comp (A.s r)
  let left := koszulF2SecondLinear31 A el (koszulTransferM231 A eu x y)
  let right := koszulSign k (p-1) •
    ((koszulF2SecondLinear31 A er x).comp (originalTransferM2SecondLinear31 A ev y))
  front + rear - left - right

def originalTransferF3ThirdLinear31 {p q r u v n : ℤ}
    (eu : p+q=u+1) (ev : q+r=v+1)
    (el : (u+1)+r=(n+1)+1) (er : p+(v+1)=(n+1)+1)
    (x : J I p → k) (y : J I q → k) :
    (J I r → k) →ₗ[k] (SideData.KoszulC b).X n :=
  -((A.t n).comp (originalCubicDefectThirdLinear31 A eu ev el er x y))

def originalTransferM3ThirdLinear31 {p q r u v n : ℤ}
    (eu : p+q=u+1) (ev : q+r=v+1)
    (el : (u+1)+r=(n+1)+1) (er : p+(v+1)=(n+1)+1)
    (x : J I p → k) (y : J I q → k) :
    (J I r → k) →ₗ[k] (J I (n+1) → k) :=
  (A.p (n+1)).comp (originalCubicDefectThirdLinear31 A eu ev el er x y)

theorem originalTransferF3ThirdLinear_read31 {p q r u v n : ℤ}
    (eu : p+q=u+1) (ev : q+r=v+1)
    (el : (u+1)+r=(n+1)+1) (er : p+(v+1)=(n+1)+1)
    (x : J I p → k) (y : J I q → k) (z : J I r → k) :
    originalTransferF3ThirdLinear31 A eu ev el er x y z =
      koszulTransferF331 A eu ev el er x y z := rfl

theorem originalTransferM3ThirdLinear_read31 {p q r u v n : ℤ}
    (eu : p+q=u+1) (ev : q+r=v+1)
    (el : (u+1)+r=(n+1)+1) (er : p+(v+1)=(n+1)+1)
    (x : J I p → k) (y : J I q → k) (z : J I r → k) :
    originalTransferM3ThirdLinear31 A eu ev el er x y z =
      koszulTransferM331 A eu ev el er x y z := rfl

#print axioms originalTransferF3ThirdLinear_read31
#print axioms originalTransferM3ThirdLinear_read31
end HigherReconstruction.ContactDescent.Small.KoszulChoice
end
