import HigherReconstruction.PaperJoins.Sec085NativeRegularGeneratorQuasiIsExactOldEdge
import HigherReconstruction.PaperJoins.Sec085GenuineCommonKellerSourceFromOriginalCoordinateRead

/-! One ordinary marked fibrant factorization j of the singleton,
not separately chosen objects, arrows, and compatibility equations.
The ordinary Morita facts on j are quasi-full-faithfulness on the one
representable and thick generation by its actual image. The old strict
algebra edge and its identification with the very same j are outputs. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined
open CategoryTheory HHPrimitive.COS HHBarMap.DGSide Periodic PointRecovery.Morita
open Periodic.Cat
open DiagonalTower (Quasi)
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1300000
variable {k : Type} [Field k] (F : KellerTabuada410ModelFrame85 (NativeLargeDGCat85 k))
  (K : _root_.HigherReconstruction.Periodic.Cat.Perfect.{0,1} k) (D : AlgebraDG k)

def actualChosenKellerSourceFromSingleMarkedMoritaCofibration85
    (rd : DG.NativeKellerSelectedQuotientRead85 K D)
    (j : nativeOriginalLiftedSingleton85 D ⟶ nativeOriginalLiftedWorld85 (K.perf D))
    (cof : F.trivialCof j)
    (ff : Quasi (j.strict.map PUnit.unit PUnit.unit))
    (gen : (K.perf D).G.Generator (j.obj PUnit.unit)) :
    ChosenPhysicalKellerRegularSource85 F K D := by
  let a := actualMarkedActionRecoveredFromNativeRegularArrow85 j
  let e : Edge D ((K.perf D).B.endDG (j.obj PUnit.unit)) :=
    ⟨a.act,actualNativeRegularHomQuasiGivesExactOldAlgebraEdge85 j ff⟩
  have hj : F.trivialCof (nativeLiftedMarkedBoothAction85 a) :=
    (actualNativeRegularArrowIsLiteralReembeddingOfRecoveredAction85 j).symm ▸ cof
  exact actualChosenPhysicalKellerRegularSourceFromOriginalCoordinates85 F K D rd
    (j.obj PUnit.unit) gen e hj

#print axioms actualChosenKellerSourceFromSingleMarkedMoritaCofibration85
end HigherReconstruction.PeifferBar.Adjoined
end
