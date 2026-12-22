import HigherReconstruction.HRMarkedOriginalWholeInChosenGraph31
import HigherReconstruction.HRMarkedOriginalWholeInDense31

/-! Feed the original fullFrame decoder the same right-inverse graph
class, precisely in the ordinary point-word transfer of proposition 2.5. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.Axis.MatrixBar.FirstJet.Chart
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar DiagonalTower DiagonalOrdinary
open DiagonalRight DiagonalPhi DiagonalTensor DiagonalDGA DiagonalComparison
open PointRecovery PointRecovery.Morita DiagonalPowerBoxes Hyper
open PointRecovery.Morita.Hoch Table.Graph Table.Walk
open HigherReconstruction.Characteristic.DiagonalBar.Paint
universe u v
variable {k : Type u} {I : Type v} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
    {b : I → P k I} {T : Finset I} (C : Chart T b) (H : Hoch.Standard.{u,v} k)
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 125000
set_option maxRecDepth 5000

abbrev originalUniformPointWords31 :
    PointWords C (H.panels.large.atCat C.geometry).loops :=
  C.pathPoint H.panels (C.rawOf H.uniform).ordinary (C.rawOf H.uniform).dense

theorem originalUniformPointWords_GraphRead31
    (x : (H.panels.large.atCat C.geometry).groups.X (-1)) :
    (C.originalUniformPointWords31 H).run.run (-1) x =
      (C.rawOf H.uniform).ordinary.run.run (-1) ((C.originalWholeInGraphLeft31 H).run.run (-1)
        (((C.originalWholeInGraphRight31 H).run.inv (C.originalWholeInGraphRightBij31 H)).run (-1) x)) :=
  congrArg ((C.rawOf H.uniform).ordinary.run.run (-1)) (C.originalWholeInChosenGraphRead31 H x)

theorem originalUniformPointWords_bij31 : (C.originalUniformPointWords31 H).run.Bij :=
  (C.rawOf H.uniform).ordinary.via_bij (C.atGenerator H.panels) (C.originalWholeIn_atGenerator_bij31 H)

#print axioms originalUniformPointWords_GraphRead31
#print axioms originalUniformPointWords_bij31
end HigherReconstruction.Characteristic.K.Axis.MatrixBar.FirstJet.Chart
