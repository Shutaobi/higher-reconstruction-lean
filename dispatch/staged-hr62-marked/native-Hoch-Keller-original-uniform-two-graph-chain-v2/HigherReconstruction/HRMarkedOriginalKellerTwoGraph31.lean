import HigherReconstruction.HRMarkedOriginalUniformPointGraph31
import HigherReconstruction.HRMarkedOriginalUniformAuxiliary31

/-! Compose the two actual chosen graph calculations in the paper's
point argument: the full ordinary decode of the whole-point graph and
the exact native auxiliary inverse of the original reduced restriction. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.Axis.MatrixBar.FirstJet.Chart
open MvPowerSeries FormalDiagonalHessian DiagonalWeights DiagonalTower DiagonalOrdinary
open DiagonalRight DiagonalDGA DiagonalComparison
open PointRecovery PointRecovery.Morita
open BarTriangular BarCoderivation BarVariation BarMarked BarDesuspension HHBarMap
open DiagonalBar.Paint
universe u v
variable {k : Type u} {I : Type v} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
  {b : I → P k I} {T : Finset I} (C : Chart T b) (H : Hoch.Standard.{u,v} k)
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 5500

theorem originalKellerTwoGraph_read31 (x : (H.panels.large.atCat C.geometry).groups.X (-1)) :
    (C.rawOf H.uniform).keller.small.pull.run (-1)
      ((C.originalUniformPointWords31 H).run.run (-1) x) =
    (C.auxiliary.inv C.auxiliary_bij).run (-1)
      ((C.rawOf H.uniform).ordinary.run.run (-1)
        ((C.originalWholeInGraphLeft31 H).run.run (-1)
          (((C.originalWholeInGraphRight31 H).run.inv
            (C.originalWholeInGraphRightBij31 H)).run (-1) x))) := by
  exact
    (C.originalUniformKeller_auxiliary_inv31 H
      ((C.originalUniformPointWords31 H).run.run (-1) x)).trans
      (congrArg ((C.auxiliary.inv C.auxiliary_bij).run (-1))
        (C.originalUniformPointWords_GraphRead31 H x))

#print axioms originalKellerTwoGraph_read31
end HigherReconstruction.Characteristic.K.Axis.MatrixBar.FirstJet.Chart
