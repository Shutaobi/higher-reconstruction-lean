import HigherReconstruction.HRMarkedOriginalKellerAuxiliaryInverse31
import HigherReconstruction.DiagonalSignedStandard
import HigherReconstruction.DiagonalPaintAtlas

/-! Pin the accepted auxiliary inverse to the actual raw Keller package
used by proposition25_uniform, with the same chosen Standard. -/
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
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 125000
set_option maxRecDepth 4500

theorem originalUniformKeller_auxiliary_inv31 (x : (fullValues b).X (-1)) :
    (C.rawOf H.uniform).keller.small.pull.run (-1) x =
      (C.auxiliary.inv C.auxiliary_bij).run (-1) x :=
  audit_rawKeller_small_is_auxiliary_inv31 (C.rawOf H.uniform) x

#print axioms originalUniformKeller_auxiliary_inv31
end HigherReconstruction.Characteristic.K.Axis.MatrixBar.FirstJet.Chart
