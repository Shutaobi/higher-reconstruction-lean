import HigherReconstruction.DiagonalBRTVKoszulOriginalSignedStasheff31
import HigherReconstruction.DiagonalBRTVKoszulOriginalBinaryLinearity31

/-! The residual two nested M₂ insertion pairs vanish before making
the arity-four cohomology projection. Apply the actual cochain
F₂ linear maps to the already verified original signed M₂ identities. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.KoszulChoice
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.Characteristic.K HigherReconstruction.Characteristic.K.Axis.Residual
open HigherReconstruction.BarCoderivation
open scoped Classical
variable {k I : Type} [Field k] [Fintype I] {b : I → P k I} (A : Retraction b)
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 145000

theorem koszulQuarticNestedM2_first_zero31 {p q r s u v j n : ℤ}
    (eu : p+q=u+1) (ev : q+r=v+1)
    (el : (u+1)+r=j+1) (er : p+(v+1)=j+1) (e : (j+1)+s=(n+1)+1)
    (x : J I p → k) (y : J I q → k) (z : J I r → k) (w : J I s → k) :
    koszulTransferF231 A e (koszulTransferM231 A el (koszulTransferM231 A eu x y) z) w +
      koszulSign k (p-1) •
        koszulTransferF231 A e (koszulTransferM231 A er x (koszulTransferM231 A ev y z)) w = 0 := by
  have h := congrArg (⇑(koszulF2FirstLinear31 A e w))
    (koszulTransferM2_stasheffThree31 A eu ev el er x y z)
  simpa only [map_add,map_smul,map_zero,koszulF2FirstLinear_read31] using h

theorem koszulQuarticNestedM2_last_zero31 {p q r s u v j n : ℤ}
    (eu : q+r=u+1) (ev : r+s=v+1)
    (el : (u+1)+s=j+1) (er : q+(v+1)=j+1) (e : p+(j+1)=(n+1)+1)
    (x : J I p → k) (y : J I q → k) (z : J I r → k) (w : J I s → k) :
    koszulTransferF231 A e x (koszulTransferM231 A el (koszulTransferM231 A eu y z) w) +
      koszulSign k (q-1) •
        koszulTransferF231 A e x (koszulTransferM231 A er y (koszulTransferM231 A ev z w)) = 0 := by
  have h := congrArg (⇑(koszulF2SecondLinear31 A e x))
    (koszulTransferM2_stasheffThree31 A eu ev el er y z w)
  simpa only [map_add,map_smul,map_zero,koszulF2SecondLinear_read31] using h

#print axioms koszulQuarticNestedM2_first_zero31
#print axioms koszulQuarticNestedM2_last_zero31
end HigherReconstruction.ContactDescent.Small.KoszulChoice
end
