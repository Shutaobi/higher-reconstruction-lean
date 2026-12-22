import HigherReconstruction.DiagonalBRTVKoszulOriginalFlatProductDiff31
import HigherReconstruction.DiagonalBRTVKoszulOriginalCubicCutSigns31

/-! The two genuine source insertion terms in the original cubic relation,
with m₂ and F₂ as already checked in the same Koszul SDR. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.KoszulChoice
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.Characteristic.K HigherReconstruction.Characteristic.K.Axis.Residual
open HigherReconstruction.BarCoderivation
open scoped Classical
variable {k I : Type} [Field k] [Fintype I] {b : I → P k I} (A : Retraction b)
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 145000

def koszulCubicInnerLeft31 {p q r u t : ℤ} (eu : p+q=u+1) (et : (u+1)+r=t+1)
    (x : J I p → k) (y : J I q → k) (z : J I r → k) : (SideData.KoszulC b).X t :=
  koszulTransferF231 A et (koszulTransferM231 A eu x y) z

def koszulCubicInnerRight31 {p q r v t : ℤ} (ev : q+r=v+1) (et : p+(v+1)=t+1)
    (x : J I p → k) (y : J I q → k) (z : J I r → k) : (SideData.KoszulC b).X t :=
  koszulSign k (p-1) • koszulTransferF231 A et x (koszulTransferM231 A ev y z)

theorem koszulCubicInnerSign31 {p q u : ℤ} (e : p+q=u+1) :
    koszulSign k (u+1-1) = -(koszulSign k ((p-1)+(q-1))) := by
  rw [show u+1-1 = ((p-1)+(q-1))+1 by omega,
    koszulCubicPrefixSucc31,
    show ((p-1)+(q-1))+1-1 = (p-1)+(q-1) by omega]

theorem koszulCubicInnerLeft_diff31 {p q r u t : ℤ} (eu : p+q=u+1) (et : (u+1)+r=t+1)
    (x : J I p → k) (y : J I q → k) (z : J I r → k) :
    into b false (t+1) ((SideData.KoszulC b).d t (koszulCubicInnerLeft31 A eu et x y z)) =
      into b false (t+1) (A.s (t+1) (koszulTransferM231 A et (koszulTransferM231 A eu x y) z)) +
      koszulSign k ((p-1)+(q-1)) •
        Square.product (into b false (u+1) (A.s (u+1) (koszulTransferM231 A eu x y)))
          (into b false r (A.s r z)) := by
  rw [koszulCubicInnerLeft31,koszulTransferFlatF2_diff31 A et,
    koszulCubicInnerSign31 (k:=k) eu]
  have sm (w : Square.Flat k I) :
      (-(koszulSign k ((p-1)+(q-1)))) • w = -(koszulSign k ((p-1)+(q-1)) • w) :=
    neg_smul (koszulSign k ((p-1)+(q-1))) w
  rw [sm,sub_neg_eq_add]

theorem koszulCubicInnerRight_diff31 {p q r v t : ℤ} (ev : q+r=v+1) (et : p+(v+1)=t+1)
    (x : J I p → k) (y : J I q → k) (z : J I r → k) :
    into b false (t+1) ((SideData.KoszulC b).d t (koszulCubicInnerRight31 A ev et x y z)) =
      koszulSign k (p-1) •
        into b false (t+1) (A.s (t+1) (koszulTransferM231 A et x (koszulTransferM231 A ev y z))) -
      Square.product (into b false p (A.s p x))
        (into b false (v+1) (A.s (v+1) (koszulTransferM231 A ev y z))) := by
  rw [koszulCubicInnerRight31,map_smul,map_smul,koszulTransferFlatF2_diff31 A et,
    smul_sub,smul_smul,Characteristic.sign_square,one_smul]

#print axioms koszulCubicInnerSign31
#print axioms koszulCubicInnerLeft_diff31
#print axioms koszulCubicInnerRight_diff31
end HigherReconstruction.ContactDescent.Small.KoszulChoice
