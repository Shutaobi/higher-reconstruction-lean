import HigherReconstruction.MBClean

/-! The two-input transfer on the literal original Koszul End dg algebra,
using the actual SDR projections and homotopy. The LH homotopy is −t. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.KoszulChoice
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.Characteristic.K
open HigherReconstruction.DiagonalWeights HigherReconstruction.DiagonalTower
open HigherReconstruction.BarTriangular
open scoped Classical
variable {k I : Type} [Field k] [Fintype I] {b : I → P k I}
  (A : Retraction b)
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 135000

def koszulLiftProduct31 {p q n : ℤ} (he : p+q=n)
    (x : J I p → k) (y : J I q → k) : (SideData.KoszulC b).X n :=
  (HExt.model b false).m he (A.s p x) (A.s q y)

theorem koszulLiftProduct_closed31 {p q n : ℤ} (he : p+q=n)
    (x : J I p → k) (y : J I q → k) :
    (SideData.KoszulC b).d n (koszulLiftProduct31 A he x y) = 0 := by
  rw [koszulLiftProduct31,(HExt.model b false).leibniz he,A.ds p x,A.ds q y]
  simp only [map_zero,LinearMap.zero_apply,HigherReconstruction.DiagonalEnriched.twist_zero,add_zero]

def koszulSignedLiftProduct31 {p q n : ℤ} (he : p+q=n)
    (x : J I p → k) (y : J I q → k) : (SideData.KoszulC b).X n :=
  HigherReconstruction.BarCoderivation.koszulSign k (p-1) • koszulLiftProduct31 A he x y

theorem koszulSignedLiftProduct_closed31 {p q n : ℤ} (he : p+q=n)
    (x : J I p → k) (y : J I q → k) :
    (SideData.KoszulC b).d n (koszulSignedLiftProduct31 A he x y) = 0 := by
  rw [koszulSignedLiftProduct31,map_smul,koszulLiftProduct_closed31 A he,smul_zero]

def koszulTransferM231 {p q n : ℤ} (he : p+q=n)
    (x : J I p → k) (y : J I q → k) : J I n → k :=
  A.p n (koszulSignedLiftProduct31 A he x y)

def koszulTransferF231 {p q n : ℤ} (he : p+q=n+1)
    (x : J I p → k) (y : J I q → k) : (SideData.KoszulC b).X n :=
  -(A.t n (koszulSignedLiftProduct31 A he x y))

theorem koszulTransfer_arityTwo31 {p q n : ℤ} (he : p+q=n+1)
    (x : J I p → k) (y : J I q → k) :
    (SideData.KoszulC b).d n (koszulTransferF231 A he x y) +
        koszulSignedLiftProduct31 A he x y =
      A.s (n+1) (koszulTransferM231 A he x y) := by
  have e := A.deforms n (koszulSignedLiftProduct31 A he x y)
  rw [koszulSignedLiftProduct_closed31 A he x y,map_zero,add_zero] at e
  simp only [koszulTransferF231,koszulTransferM231,map_neg,e,neg_sub]
  abel

#print axioms koszulLiftProduct_closed31
#print axioms koszulSignedLiftProduct_closed31
#print axioms koszulTransfer_arityTwo31
end HigherReconstruction.ContactDescent.Small.KoszulChoice
