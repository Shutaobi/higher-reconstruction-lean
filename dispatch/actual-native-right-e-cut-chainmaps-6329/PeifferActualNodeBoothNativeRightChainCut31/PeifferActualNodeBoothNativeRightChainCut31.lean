import HigherReconstruction.PeifferBoothNativeRightChainCut31
import HigherReconstruction.PeifferActualNodeBoothNativeRightCochainCut31

/-! The same completed-node right-module chain maps cut into the previous
actual R-cochain model. No localization is used. -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node
open FiniteQuotient.Standard FiniteQuotient.Corner
universe u

variable (k : Type u) [Field k] [NeZero (2:k)]
  {D E F : ActualNodeBoothNativeRightCochain31 k}

abbrev actualNodeBoothNativeRightChainCut31 (f : NativeRightChain31 D E) :
    DiagonalTower.Chain (actualNodeBoothNativeRightCochainCut31 k D)
      (actualNodeBoothNativeRightCochainCut31 k E) :=
  (C (ground k).R (ground k).G).nativeRightChainCut31 f

theorem actualNodeBoothNativeRightChainCut_app_val31 (f : NativeRightChain31 D E) (n : ℤ)
    (x : (C (ground k).R (ground k).G).NativeRightCut31 (D.X n)) :
    ((actualNodeBoothNativeRightChainCut31 k f).app n x).val = f.app n x.val :=
  (C (ground k).R (ground k).G).nativeRightChainCut_app_val31 f n x

theorem actualNodeBoothNativeRightChainCut_comp31
    (g : NativeRightChain31 E F) (f : NativeRightChain31 D E) :
    actualNodeBoothNativeRightChainCut31 k (nativeRightChainComp31 g f) =
      DiagonalTower.Chain.comp (actualNodeBoothNativeRightChainCut31 k g)
        (actualNodeBoothNativeRightChainCut31 k f) :=
  (C (ground k).R (ground k).G).nativeRightChainCut_comp31 g f

theorem actualNodeBoothNativeRightChainCut_id31
    (D : ActualNodeBoothNativeRightCochain31 k) :
    actualNodeBoothNativeRightChainCut31 k (nativeRightChainId31 D) =
      DiagonalTower.Chain.id (actualNodeBoothNativeRightCochainCut31 k D) :=
  (C (ground k).R (ground k).G).nativeRightChainCut_id31 D

#print axioms actualNodeBoothNativeRightChainCut_app_val31
#print axioms actualNodeBoothNativeRightChainCut_comp31
#print axioms actualNodeBoothNativeRightChainCut_id31
end HigherReconstruction.ResidueDual.Node
