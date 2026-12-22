import HigherReconstruction.DiagonalBRTVKoszulOriginalFlatProductDiff31
import HigherReconstruction.DiagonalBRTVKoszulOriginalCubicCutSigns31

/-! The two actual three-letter target cut terms, with the first and
second prefix signs. Read their differentials in the original Flat chart. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.KoszulChoice
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.Characteristic.K HigherReconstruction.Characteristic.K.Axis.Residual
open HigherReconstruction.BarCoderivation
open scoped Classical
variable {k I : Type} [Field k] [Fintype I] {b : I → P k I} (A : Retraction b)
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 145000

def koszulCubicFront31 {p q r v t : ℤ} (ev : q+r=v+1) (et : p+v=t)
    (x : J I p → k) (y : J I q → k) (z : J I r → k) : (SideData.KoszulC b).X t :=
  koszulSign k (p-1) •
    (HExt.model b false).m et (A.s p x) (koszulTransferF231 A ev y z)

def koszulCubicRear31 {p q r u t : ℤ} (eu : p+q=u+1) (et : u+r=t)
    (x : J I p → k) (y : J I q → k) (z : J I r → k) : (SideData.KoszulC b).X t :=
  koszulSign k ((p-1)+(q-1)) •
    (HExt.model b false).m et (koszulTransferF231 A eu x y) (A.s r z)

theorem koszulCubicFront_diff31 {p q r v t : ℤ} (ev : q+r=v+1) (et : p+v=t)
    (x : J I p → k) (y : J I q → k) (z : J I r → k) :
    into b false (t+1) ((SideData.KoszulC b).d t (koszulCubicFront31 A ev et x y z)) =
      koszulSign k (q-1) • Square.product (into b false p (A.s p x))
        (Square.product (into b false q (A.s q y)) (into b false r (A.s r z))) -
      Square.product (into b false p (A.s p x))
        (into b false (v+1) (A.s (v+1) (koszulTransferM231 A ev y z))) := by
  rw [koszulCubicFront31,map_smul,map_smul,into_diff,into_mul,
    koszulFlatClosedLeftDiff31 A et x,smul_smul,koszulCubicFrontScalar31 (k:=k) p]
  let z₀ : Square.Flat k I := Square.product (into b false p (A.s p x))
    (into b false (v+1) ((SideData.KoszulC b).d v (koszulTransferF231 A ev y z)))
  change (-1 : k) • z₀ = _
  calc
    _ = -z₀ := by simpa only [one_smul] using (neg_smul (1 : k) z₀)
    _ = _ := by
      dsimp only [z₀]
      rw [koszulTransferFlatF2_diff31 A ev y z,koszulFlatProductRightSub31,Square.right_smul,neg_sub]

theorem koszulCubicRear_diff31 {p q r u t : ℤ} (eu : p+q=u+1) (et : u+r=t)
    (x : J I p → k) (y : J I q → k) (z : J I r → k) :
    into b false (t+1) ((SideData.KoszulC b).d t (koszulCubicRear31 A eu et x y z)) =
      koszulSign k ((p-1)+(q-1)) •
        Square.product (into b false (u+1) (A.s (u+1) (koszulTransferM231 A eu x y)))
          (into b false r (A.s r z)) -
      koszulSign k (q-1) • Square.product
        (Square.product (into b false p (A.s p x)) (into b false q (A.s q y)))
        (into b false r (A.s r z)) := by
  rw [koszulCubicRear31,map_smul,map_smul,into_diff,into_mul,
    koszulFlatClosedRightDiff31 A et _ z,koszulTransferFlatF2_diff31 A eu x y,
    koszulFlatProductLeftSub31,Square.left_smul,smul_sub,smul_smul,koszulCubicRearScalar31]

#print axioms koszulCubicFront_diff31
#print axioms koszulCubicRear_diff31
end HigherReconstruction.ContactDescent.Small.KoszulChoice
