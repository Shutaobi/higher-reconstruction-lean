import HigherReconstruction.PeifferBoothNativeRightCutHomogeneous31
import HigherReconstruction.PeifferActualNodeBoothNativeRightBoundedCut31

/-! The same right-linear homogeneous components land in the exact
BoundedCoh.Homogeneous type of the original Θ, using the existing
bounded cut labels and their original finite terms and support. -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node
open Characteristic.K.HExt.Polar.BRTV FiniteQuotient.Standard FiniteQuotient.Corner
universe u

variable (k : Type u) [Field k] [NeZero (2:k)]
  {D E : ActualNodeBoothNativeRightCochain31 k}
  {loD hiD loE hiE : ℤ}
  (fd : ∀ i : ℤ, Module.Finite (ActualNodeBoothRightRegular31 k) (D.X i))
  (sd : ∀ i : ℤ, i < loD ∨ hiD < i → Subsingleton (D.X i))
  (fe : ∀ i : ℤ, Module.Finite (ActualNodeBoothRightRegular31 k) (E.X i))
  (se : ∀ i : ℤ, i < loE ∨ hiE < i → Subsingleton (E.X i))

def actualNodeBoothBoundedCutHomogeneous31 (p : ℤ) (f : NativeRightHomogeneous31 D E p) :
    BoundedCoh.Homogeneous
      (actualNodeBoothNativeRightBoundedCut31 k D loD hiD fd sd)
      (actualNodeBoothNativeRightBoundedCut31 k E loE hiE fe se) p :=
  (C (ground k).R (ground k).G).nativeRightCutHomogeneous31 p f

theorem actualNodeBoothBoundedCutHomogeneous_val31 (p : ℤ) (f : NativeRightHomogeneous31 D E p)
    (i : ℤ) (x : (C (ground k).R (ground k).G).NativeRightCut31 (D.X i)) :
    (actualNodeBoothBoundedCutHomogeneous31 k fd sd fe se p f i x).val = f i x.val :=
  (C (ground k).R (ground k).G).nativeRightCutHomogeneous_app_val31 p f i x

#print axioms actualNodeBoothBoundedCutHomogeneous31
#print axioms actualNodeBoothBoundedCutHomogeneous_val31
end HigherReconstruction.ResidueDual.Node
