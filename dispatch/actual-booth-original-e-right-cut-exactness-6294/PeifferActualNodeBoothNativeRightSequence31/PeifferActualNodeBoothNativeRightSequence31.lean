import HigherReconstruction.PeifferBoothNativeRightCutExact31
import HigherReconstruction.PeifferActualNodeBoothRightECut31

/-! Exact cut of an actual native right-Lambda sequence for the original
completed node: original R and original free projector throughout. -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node
open FiniteQuotient.Standard MulOpposite
universe u

variable (k : Type u) [Field k] [NeZero (2:k)]
  {X Y Z : Type u} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
  [Module (ActualNodeBoothRightRegular31 k) X] [Module (ActualNodeBoothRightRegular31 k) Y]
  [Module (ActualNodeBoothRightRegular31 k) Z]

theorem actualNodeBoothNativeRightCut_mem31 (x : X) :
    x ∈ (C (ground k).R (ground k).G).nativeRightCutSubmodule31 X ↔
      op ((C (ground k).R (ground k).G).data k).e • x = x :=
  Iff.rfl

theorem actualNodeBoothNativeRightCut_exact31
    (f : X →ₗ[ActualNodeBoothRightRegular31 k] Y)
    (g : Y →ₗ[ActualNodeBoothRightRegular31 k] Z) (hfg : Function.Exact f g) :
    Function.Exact ((C (ground k).R (ground k).G).nativeRightCutMap31 f)
      ((C (ground k).R (ground k).G).nativeRightCutMap31 g) :=
  (C (ground k).R (ground k).G).nativeRightCut_exact31 f g hfg

theorem actualNodeBoothNativeRightCut_shortExact31
    (f : X →ₗ[ActualNodeBoothRightRegular31 k] Y)
    (g : Y →ₗ[ActualNodeBoothRightRegular31 k] Z)
    (hf : Function.Injective f) (hfg : Function.Exact f g) (hg : Function.Surjective g) :
    Function.Injective ((C (ground k).R (ground k).G).nativeRightCutMap31 f) ∧
      Function.Exact ((C (ground k).R (ground k).G).nativeRightCutMap31 f)
        ((C (ground k).R (ground k).G).nativeRightCutMap31 g) ∧
      Function.Surjective ((C (ground k).R (ground k).G).nativeRightCutMap31 g) :=
  (C (ground k).R (ground k).G).nativeRightCut_shortExact31 f g hf hfg hg

#print axioms actualNodeBoothNativeRightCut_mem31
#print axioms actualNodeBoothNativeRightCut_exact31
#print axioms actualNodeBoothNativeRightCut_shortExact31
end HigherReconstruction.ResidueDual.Node
