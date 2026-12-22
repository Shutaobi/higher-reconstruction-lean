import HigherReconstruction.DiagonalBRTVKoszulOriginalProjectionCycle31

/-! The actual native projected product is associative because the
given chosen A.s A.p replaces a closed factor only by a boundary. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.KoszulChoice
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.Characteristic.K HigherReconstruction.Characteristic.K.Axis.Residual
open HigherReconstruction.BarCoderivation
open scoped Classical
variable {k I : Type} [Field k] [Fintype I] {b : I → P k I} (A : Retraction b)
local notation "X" => (SideData.KoszulC b)
local notation "E" => (HExt.model b false)
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 135000

def koszulTransferProduct31 {p q n : ℤ} (e : p+q=n)
    (x : J I p → k) (y : J I q → k) : J I n → k :=
  A.p n (koszulLiftProduct31 A e x y)

theorem koszulTransferM2_unsigned31 {p q n : ℤ} (e : p+q=n)
    (x : J I p → k) (y : J I q → k) :
    koszulTransferM231 A e x y =
      koszulSign k (p-1) • koszulTransferProduct31 A e x y := by
  rw [koszulTransferM231,koszulSignedLiftProduct31,map_smul,koszulTransferProduct31]

theorem koszulTransferProduct_leftScalar31 {p q n : ℤ} (e : p+q=n) (a : k)
    (x : J I p → k) (y : J I q → k) :
    koszulTransferProduct31 A e (a • x) y = a • koszulTransferProduct31 A e x y := by
  simp only [koszulTransferProduct31,koszulLiftProduct31,map_smul,LinearMap.smul_apply]

theorem koszulTransferProduct_rightScalar31 {p q n : ℤ} (e : p+q=n) (a : k)
    (x : J I p → k) (y : J I q → k) :
    koszulTransferProduct31 A e x (a • y) = a • koszulTransferProduct31 A e x y := by
  simp only [koszulTransferProduct31,koszulLiftProduct31,map_smul]

theorem koszulLiftProductAssociative31 {p q r u v t : ℤ}
    (eu : p+q=u+1) (ev : q+r=v+1) (el : (u+1)+r=t+1) (er : p+(v+1)=t+1)
    (x : J I p → k) (y : J I q → k) (z : J I r → k) :
    E.m el (koszulLiftProduct31 A eu x y) (A.s r z) =
      E.m er (A.s p x) (koszulLiftProduct31 A ev y z) := by
  apply into_inj b false (t+1)
  simp only [koszulLiftProduct31,into_mul,Square.associative]

theorem koszulTransferProduct_assoc31 {p q r u v t : ℤ}
    (eu : p+q=u+1) (ev : q+r=v+1) (el : (u+1)+r=t+1) (er : p+(v+1)=t+1)
    (x : J I p → k) (y : J I q → k) (z : J I r → k) :
    koszulTransferProduct31 A el (koszulTransferProduct31 A eu x y) z =
      koszulTransferProduct31 A er x (koszulTransferProduct31 A ev y z) := by
  calc
    _ = A.p (t+1) (E.m el (koszulLiftProduct31 A eu x y) (A.s r z)) :=
      koszulProjection_leftCycle31 A (show u+r=t by omega) _
        (koszulLiftProduct_closed31 A eu x y) z
    _ = A.p (t+1) (E.m er (A.s p x) (koszulLiftProduct31 A ev y z)) :=
      congrArg (⇑(A.p (t+1))) (koszulLiftProductAssociative31 A eu ev el er x y z)
    _ = _ := (koszulProjection_rightCycle31 A (show p+v=t by omega) x _
      (koszulLiftProduct_closed31 A ev y z)).symm

#print axioms koszulTransferProduct_leftScalar31
#print axioms koszulTransferProduct_rightScalar31
#print axioms koszulLiftProductAssociative31
#print axioms koszulTransferProduct_assoc31
end HigherReconstruction.ContactDescent.Small.KoszulChoice
