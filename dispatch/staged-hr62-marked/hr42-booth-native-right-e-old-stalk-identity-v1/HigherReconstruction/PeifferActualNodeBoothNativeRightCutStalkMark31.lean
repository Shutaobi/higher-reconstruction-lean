import HigherReconstruction.PeifferActualNodeBoothNativeRightCutMark31
import HigherReconstruction.PeifferActualNodeBoothCutStalkSplit31

/-! Use the original commutative stalk functor on the compared arrows.
These are the old marked incl, proj and idempotent, not newly chosen
chain classes. -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node
open Characteristic.K.HExt.Polar.BRTV
open SYStalk FiniteQuotient.Standard
universe u
variable (k : Type u) [Field k] [NeZero (2:k)]

theorem actualNodeBoothNativeCutStalkIncl_eq31 :
    StalkComplex.morphism (M := actualNodeBoothRightECutCoh31 k)
      (N := actualNodeBoothRegularColumnCoh31 k) (actualNodeBoothNativeCutInclOnOld31 k) =
      actualNodeBoothCutStalkIncl31 k :=
  congrArg (fun f : ActualNodeBoothRightECut31 k →ₗ[(ground k).R] ActualNodeBoothColumn31 k =>
    StalkComplex.morphism (M := actualNodeBoothRightECutCoh31 k)
      (N := actualNodeBoothRegularColumnCoh31 k) f)
    (actualNodeBoothNativeCutInclOnOld_eq31 k)

theorem actualNodeBoothNativeCutStalkProj_eq31 :
    StalkComplex.morphism (M := actualNodeBoothRegularColumnCoh31 k)
      (N := actualNodeBoothRightECutCoh31 k) (actualNodeBoothNativeCutProjOnOld31 k) =
      actualNodeBoothCutStalkProj31 k :=
  congrArg (fun f : ActualNodeBoothColumn31 k →ₗ[(ground k).R] ActualNodeBoothRightECut31 k =>
    StalkComplex.morphism (M := actualNodeBoothRegularColumnCoh31 k)
      (N := actualNodeBoothRightECutCoh31 k) f)
    (actualNodeBoothNativeCutProjOnOld_eq31 k)

theorem actualNodeBoothNativeCutStalkIdem_eq31 :
    StalkComplex.morphism (M := actualNodeBoothRegularColumnCoh31 k)
      (N := actualNodeBoothRegularColumnCoh31 k)
      (actualNodeBoothNativeCutRegularOnOld31 k ((C (ground k).R (ground k).G).data k).e) =
      actualNodeBoothCutStalkIdem31 k :=
  congrArg (fun f : Module.End (ground k).R (ActualNodeBoothColumn31 k) =>
    StalkComplex.morphism (M := actualNodeBoothRegularColumnCoh31 k)
      (N := actualNodeBoothRegularColumnCoh31 k) f)
    (actualNodeBoothNativeCutRegularOnOld_eq31 k ((C (ground k).R (ground k).G).data k).e)

#print axioms actualNodeBoothNativeCutStalkIncl_eq31
#print axioms actualNodeBoothNativeCutStalkProj_eq31
#print axioms actualNodeBoothNativeCutStalkIdem_eq31
end HigherReconstruction.ResidueDual.Node
