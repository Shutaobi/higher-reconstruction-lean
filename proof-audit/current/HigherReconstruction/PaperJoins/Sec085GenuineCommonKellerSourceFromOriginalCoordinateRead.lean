import HigherReconstruction.PaperJoins.Sec085GenuineOriginalTriangleHasAllThreeOwnArrows
import HigherReconstruction.PaperJoins.Sec085ChosenSamePerfectSourceRegularAllGrades
import HigherReconstruction.PaperJoins.Sec085SameSelectedPerfectSourcePhysicalUniversalPair

/-! On a genuinely selected common perfect family the only facts beyond
the existing quotient-coordinate row are Keller's literal regular object,
its algebra edge, its standard thick generation, and its genuine marked
trivial-cofibration model. Source span and the exact three arrows of
every old triangle are all derived, not left as per-model clauses. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined
open CategoryTheory HHPrimitive.COS HHBarMap.DGSide Periodic PointRecovery.Morita
open Periodic.Cat
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
variable {k : Type} [Field k] (F : KellerTabuada410ModelFrame85 (NativeLargeDGCat85 k))
  (K : _root_.HigherReconstruction.Periodic.Cat.Perfect.{0,1} k) (D : AlgebraDG k)

def actualChosenPhysicalKellerRegularSourceFromOriginalCoordinates85
    (rd : DG.NativeKellerSelectedQuotientRead85 K D)
    (Q : (K.perf D).O) (gen : (K.perf D).G.Generator Q)
    (edge : Edge D ((K.perf D).B.endDG Q))
    (cof : F.trivialCof (nativeLiftedMarkedBoothAction85
      (show KellerOneObjectAction85 D (K.perf D) from ⟨Q,edge.f⟩))) :
    ChosenPhysicalKellerRegularSource85 F K D where
  q := Q
  generator := gen
  edge := edge
  regularTrivialCofibration := cof
  ownCones := fun h => DG.actualGenuineOriginalTriangleHasOwnTestOnAllThreeSpecifiedArrows85
    (K.perf D).B rd.sourceRead (K.model D).fill h
  span := rd.sourceRead.total

#print axioms actualChosenPhysicalKellerRegularSourceFromOriginalCoordinates85
end HigherReconstruction.PeifferBar.Adjoined
end
