import HigherReconstruction.PeifferActualNodeBoothNativeRightCochainCut31
import HigherReconstruction.DiagonalBRTVBoundedCoh

/-! Package the same cut as the original bounded coherent R target using
only the previously provided finite terms and support bounds. -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node
open Characteristic.K.HExt.Polar.BRTV FiniteQuotient.Standard
universe u

variable (k : Type u) [Field k] [NeZero (2:k)]
  (D : ActualNodeBoothNativeRightCochain31 k)
  (lo hi : ℤ)
  (finite : ∀ n : ℤ, Module.Finite (ActualNodeBoothRightRegular31 k) (D.X n))
  (support : ∀ n : ℤ, n < lo ∨ hi < n → Subsingleton (D.X n))

def actualNodeBoothNativeRightBoundedCut31 : BoundedCoh (ground k).R where
  cochain := actualNodeBoothNativeRightCochainCut31 k D
  finiteTerm := actualNodeBoothNativeRightCochainCut_finite31 k D finite
  lower := lo
  upper := hi
  outside := actualNodeBoothNativeRightCochainCut_bounds31 k D lo hi support

theorem actualNodeBoothNativeRightBoundedCut_term31 (n : ℤ) :
    ((actualNodeBoothNativeRightBoundedCut31 k D lo hi finite support).term n).M =
      (C (ground k).R (ground k).G).NativeRightCut31 (D.X n) := rfl

theorem actualNodeBoothNativeRightBoundedCut_d_val31 (n : ℤ)
    (x : (C (ground k).R (ground k).G).NativeRightCut31 (D.X n)) :
    ((actualNodeBoothNativeRightBoundedCut31 k D lo hi finite support).cochain.d n x).val =
      D.d n x.val :=
  actualNodeBoothNativeRightCochainCut_d_val31 k D n x

#print axioms actualNodeBoothNativeRightBoundedCut31
#print axioms actualNodeBoothNativeRightBoundedCut_term31
#print axioms actualNodeBoothNativeRightBoundedCut_d_val31
end HigherReconstruction.ResidueDual.Node
