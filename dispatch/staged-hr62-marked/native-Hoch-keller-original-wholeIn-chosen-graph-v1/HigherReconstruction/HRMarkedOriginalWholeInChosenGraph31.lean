import HigherReconstruction.HRMarkedGraphFullPrismChosenTransfer31
import HigherReconstruction.DiagonalSignedStandard
import HigherReconstruction.DiagonalPaintAtlas

/-! The actual direct restriction on the original whole-point chart is
the actual left graph map after the inverse of its specified right
map. All maps use the original wholeIn and the same Standard panels. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.Axis.MatrixBar.FirstJet.Chart
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar DiagonalTower DiagonalOrdinary
open DiagonalRight DiagonalPhi DiagonalTensor DiagonalDGA DiagonalComparison
open PointRecovery PointRecovery.Morita DiagonalPowerBoxes Hyper
open PointRecovery.Morita.Hoch Table.Graph Table.Walk
universe u v
variable {k : Type u} {I : Type v} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
    {b : I → P k I} {T : Finset I} (C : Chart T b)
    (H : Hoch.Standard.{u,v} k)
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 125000
set_option maxRecDepth 4500

abbrev originalWholeInGraph31 :=
  Hoch.attach (C:=solo (ordinaryAlgebra b)) (D:=C.geometry) C.wholeIn

def originalWholeInGraphLeft31 :
    FullMap (left C.wholeIn) (left_total C.wholeIn)
      (H.panels.small.atCat (solo (ordinaryAlgebra b)))
      (H.panels.large.atCat (C.originalWholeInGraph31)) :=
  H.panels.across (C:=solo (ordinaryAlgebra b)) (D:=C.originalWholeInGraph31)
    (left C.wholeIn) (left_total C.wholeIn)

def originalWholeInGraphRight31 :
    FullMap (right C.wholeIn) (right_total C.wholeIn)
      (H.panels.large.atCat C.geometry)
      (H.panels.large.atCat (C.originalWholeInGraph31)) :=
  H.panels.large.restrict (C:=C.geometry) (D:=C.originalWholeInGraph31)
    (right C.wholeIn) (right_total C.wholeIn)

theorem originalWholeInGraphRightBij31 : (C.originalWholeInGraphRight31 H).run.Bij :=
  H.panels.quasi (C:=solo (ordinaryAlgebra b)) (D:=C.geometry) C.wholeIn

theorem originalWholeInChosenGraphRead31 (x : (H.panels.large.atCat C.geometry).groups.X (-1)) :
    (C.atGenerator H.panels).run.run (-1) x =
      (C.originalWholeInGraphLeft31 H).run.run (-1)
        (((C.originalWholeInGraphRight31 H).run.inv (C.originalWholeInGraphRightBij31 H)).run (-1) x) :=
  Model.auditFullPrism_chosenTransfer31 C.wholeIn C.whole_total
    (C.originalWholeInGraphLeft31 H) (C.originalWholeInGraphRight31 H)
    (C.atGenerator H.panels) (C.originalWholeInGraphRightBij31 H) x

#print axioms originalWholeInGraphRightBij31
#print axioms originalWholeInChosenGraphRead31
end HigherReconstruction.Characteristic.K.Axis.MatrixBar.FirstJet.Chart
