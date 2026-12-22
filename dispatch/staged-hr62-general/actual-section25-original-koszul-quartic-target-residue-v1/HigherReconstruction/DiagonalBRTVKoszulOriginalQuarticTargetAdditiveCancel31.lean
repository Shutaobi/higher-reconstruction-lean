import HigherReconstruction.DiagonalBRTVKoszulOriginalBinaryTransfer31

/-! Additive bookkeeping for the three actual target derivatives.
After associativity identifies their three pure products, precisely
the eight original mixed products remain, in insertion order. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.KoszulChoice
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.Characteristic.K HigherReconstruction.Characteristic.K.Axis.Residual
open HigherReconstruction.BarCoderivation
open scoped Classical
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 160000

theorem koszulQuarticTarget_additiveCancel31 {X : Type*} [AddCommGroup X]
    {p₁ p₂ p₃ q₁ q₂ q₃ l₁ l₂ l₃ k₁ k₂ k₃ r₁ r₂ : X}
    (h : p₁+p₂+p₃ = q₁+q₂+q₃) :
    (p₁+p₂-l₁-l₂-l₃) + ((k₁-q₁)-(k₂-p₃)) + (k₃-(q₂+q₃-r₁-r₂)) =
      k₁+r₁-l₁+r₂-l₂-k₂+k₃-l₃ := by
  calc
    _ = (k₁+r₁-l₁+r₂-l₂-k₂+k₃-l₃) + ((p₁+p₂+p₃)-(q₁+q₂+q₃)) := by abel
    _ = _ := by rw [h,sub_self,add_zero]

#print axioms koszulQuarticTarget_additiveCancel31
end HigherReconstruction.ContactDescent.Small.KoszulChoice
end
