import HigherReconstruction.PeifferBoothNativeRightCutScalarMatch31
import HigherReconstruction.PeifferActualNodeBoothRightECut31

/-! The two exact original fixed-e modules and the old regular and split
arrows, with the native restriction action compared by a linear
equivalence on the same elements. -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node
open FiniteQuotient.Standard
universe u
variable (k : Type u) [Field k] [NeZero (2:k)]

abbrev ActualNodeBoothNativeRegularCut31 :=
  (C (ground k).R (ground k).G).NativeRightCut31 (ActualNodeBoothRightRegular31 k)

abbrev ActualNodeBoothNativeSummandCut31 :=
  (C (ground k).R (ground k).G).NativeRightCut31 (ActualNodeBoothRightE31 k)

def actualNodeBoothNativeRegularCutMatch31 :
    ActualNodeBoothNativeRegularCut31 k ≃ₗ[(ground k).R] ActualNodeBoothColumn31 k :=
  (C (ground k).R (ground k).G).nativeRightCutSameFixed31 (ActualNodeBoothRightRegular31 k)

def actualNodeBoothNativeSummandCutMatch31 :
    ActualNodeBoothNativeSummandCut31 k ≃ₗ[(ground k).R] ActualNodeBoothRightECut31 k :=
  (C (ground k).R (ground k).G).nativeRightCutSameFixed31 (ActualNodeBoothRightE31 k)

def actualNodeBoothNativeCutInclOnOld31 :
    ActualNodeBoothRightECut31 k →ₗ[(ground k).R] ActualNodeBoothColumn31 k :=
  (actualNodeBoothNativeRegularCutMatch31 k).toLinearMap.comp
    (((C (ground k).R (ground k).G).nativeRightCutMap31 (actualNodeBoothRightEIncl31 k)).comp
      (actualNodeBoothNativeSummandCutMatch31 k).symm.toLinearMap)

def actualNodeBoothNativeCutProjOnOld31 :
    ActualNodeBoothColumn31 k →ₗ[(ground k).R] ActualNodeBoothRightECut31 k :=
  (actualNodeBoothNativeSummandCutMatch31 k).toLinearMap.comp
    (((C (ground k).R (ground k).G).nativeRightCutMap31 (actualNodeBoothRightEProj31 k)).comp
      (actualNodeBoothNativeRegularCutMatch31 k).symm.toLinearMap)

def actualNodeBoothNativeCutRegularOnOld31 (a : ActualNodeBoothLambda31 k) :
    Module.End (ground k).R (ActualNodeBoothColumn31 k) :=
  (actualNodeBoothNativeRegularCutMatch31 k).toLinearMap.comp
    (((C (ground k).R (ground k).G).nativeRightCutMap31 (actualNodeBoothRegularLeft31 k a)).comp
      (actualNodeBoothNativeRegularCutMatch31 k).symm.toLinearMap)

theorem actualNodeBoothNativeCutInclOnOld_eq31 :
    actualNodeBoothNativeCutInclOnOld31 k = actualNodeBoothRightECutIncl31 k :=
  LinearMap.ext (fun _ => Subtype.ext rfl)

theorem actualNodeBoothNativeCutProjOnOld_eq31 :
    actualNodeBoothNativeCutProjOnOld31 k = actualNodeBoothRightECutProj31 k :=
  LinearMap.ext (fun _ => Subtype.ext rfl)

theorem actualNodeBoothNativeCutRegularOnOld_eq31 (a : ActualNodeBoothLambda31 k) :
    actualNodeBoothNativeCutRegularOnOld31 k a = actualNodeBoothCutRegular31 k a :=
  LinearMap.ext (fun _ => Subtype.ext rfl)

#print axioms actualNodeBoothNativeRegularCutMatch31
#print axioms actualNodeBoothNativeSummandCutMatch31
#print axioms actualNodeBoothNativeCutInclOnOld_eq31
#print axioms actualNodeBoothNativeCutProjOnOld_eq31
#print axioms actualNodeBoothNativeCutRegularOnOld_eq31
end HigherReconstruction.ResidueDual.Node
