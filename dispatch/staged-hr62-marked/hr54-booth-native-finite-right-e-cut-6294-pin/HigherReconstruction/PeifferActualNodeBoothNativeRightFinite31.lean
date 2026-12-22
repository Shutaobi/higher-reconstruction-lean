import HigherReconstruction.PeifferBoothNativeRightRegularFinite31
import HigherReconstruction.PeifferBoothNativeRightCutFinite31
import HigherReconstruction.PeifferActualNodeBoothNativeRightSequence31

/-! The same actual completed node has a finite R coefficient ring,
and its canonical native right-e cut retains coherence. This does not
say the resulting R-module is projective. -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node
open FiniteQuotient.Standard
universe u
variable (k : Type u) [Field k] [NeZero (2:k)]

theorem actualNodeBoothNativeRightRegular_finite31 :
    Module.Finite (ground k).R (ActualNodeBoothRightRegular31 k) :=
  FiniteQuotient.Corner.nativeRightEndOpp_finite31
    (ground k).R ((ground k).R × (ground k).G)

theorem actualNodeBoothNativeRightBase_finite31 (X : Type u) [AddCommGroup X]
    [Module (ActualNodeBoothRightRegular31 k) X] [Module.Finite (ActualNodeBoothRightRegular31 k) X] :
    letI := FiniteQuotient.Corner.nativeRightBase31 (ground k).R ((ground k).R × (ground k).G) X
    Module.Finite (ground k).R X := by
  letI : Module.Finite (ground k).R (ActualNodeBoothRightRegular31 k) :=
    actualNodeBoothNativeRightRegular_finite31 k
  exact FiniteQuotient.Corner.nativeRightBase_finite31
    (ground k).R ((ground k).R × (ground k).G) X

theorem actualNodeBoothNativeRightCut_finite31 (X : Type u) [AddCommGroup X]
    [Module (ActualNodeBoothRightRegular31 k) X] [Module.Finite (ActualNodeBoothRightRegular31 k) X] :
    Module.Finite (ground k).R ((C (ground k).R (ground k).G).NativeRightCut31 X) := by
  letI : Module.Finite (ground k).R (ActualNodeBoothRightRegular31 k) :=
    actualNodeBoothNativeRightRegular_finite31 k
  exact (C (ground k).R (ground k).G).nativeRightCut_finite31 X

#print axioms actualNodeBoothNativeRightRegular_finite31
#print axioms actualNodeBoothNativeRightBase_finite31
#print axioms actualNodeBoothNativeRightCut_finite31
end HigherReconstruction.ResidueDual.Node
