import HigherReconstruction.DiagonalBRTVKoszulOriginalCubicClosed31
import HigherReconstruction.DiagonalBRTVKoszulOriginalCubicCutSigns31

/-! Read the four actual terms of the original cubic obstruction in
Flat. The two scalar laws use the original one-, two- and three-letter
prefixes, exactly the signs that occur in the quartic rear cut. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.KoszulChoice
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.Characteristic.K HigherReconstruction.Characteristic.K.Axis.Residual
open HigherReconstruction.BarCoderivation
open scoped Classical
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 150000

variable {k : Type} [Field k]

theorem koszulQuarticPrefixThree_timesFirst31 (p q r : ℤ) :
    koszulSign k ((p-1)+(q-1)+(r-1)) * koszulSign k (p-1) =
      koszulSign k ((q-1)+(r-1)) := by
  rw [show (p-1)+(q-1)+(r-1)=(p-1)+((q-1)+(r-1)) by omega,
    koszulCubicPrefixAdd31]
  calc
    _ = (koszulSign k (p-1) * koszulSign k (p-1)) * koszulSign k ((q-1)+(r-1)) := by ring
    _ = _ := by rw [Characteristic.sign_square,one_mul]

theorem koszulQuarticPrefixThree_timesPair31 (p q r : ℤ) :
    koszulSign k ((p-1)+(q-1)+(r-1)) * koszulSign k ((p-1)+(q-1)) =
      koszulSign k (r-1) := by
  rw [koszulCubicPrefixAdd31 (k:=k) ((p-1)+(q-1)) (r-1)]
  calc
    _ = (koszulSign k ((p-1)+(q-1)) * koszulSign k ((p-1)+(q-1))) * koszulSign k (r-1) := by ring
    _ = _ := by rw [Characteristic.sign_square,one_mul]

variable {I : Type} [Fintype I] {b : I → P k I} (A : Retraction b)

theorem koszulCubicDefect_flatRead31 {p q r u v t : ℤ}
    (eu : p+q=u+1) (ev : q+r=v+1) (el : (u+1)+r=t+1) (er : p+(v+1)=t+1)
    (x : J I p → k) (y : J I q → k) (z : J I r → k) :
    into b false t (koszulCubicDefect31 A eu ev el er x y z) =
      koszulSign k (p-1) •
        Square.product (into b false p (A.s p x)) (into b false v (koszulTransferF231 A ev y z)) +
      koszulSign k ((p-1)+(q-1)) •
        Square.product (into b false u (koszulTransferF231 A eu x y)) (into b false r (A.s r z)) -
      into b false t (koszulTransferF231 A el (koszulTransferM231 A eu x y) z) -
      koszulSign k (p-1) •
        into b false t (koszulTransferF231 A er x (koszulTransferM231 A ev y z)) := by
  simp only [koszulCubicDefect31,koszulCubicFront31,koszulCubicRear31,
    koszulCubicInnerLeft31,koszulCubicInnerRight31,map_sub,map_add,map_smul,into_mul]

#print axioms koszulQuarticPrefixThree_timesFirst31
#print axioms koszulQuarticPrefixThree_timesPair31
#print axioms koszulCubicDefect_flatRead31
end HigherReconstruction.ContactDescent.Small.KoszulChoice
end
