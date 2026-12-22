import HigherReconstruction.DiagonalBRTVFramedThickHull31
import HigherReconstruction.DiagonalSignedStandard
import HigherReconstruction.DiagonalPaintAtlas

/-! The original chart's ordinary whole-point inclusion, not a new
singleton in an isomorphic category, meets the two Keller conditions.
The external Standard supplies the restriction theorem on this very map. -/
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
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 125000
set_option maxRecDepth 4500

theorem originalWholeIn_generates_inside31 (X : C.geometry.Obj) :
    C.geometry.dg.Hull (C.wholeIn.obj ()) X :=
  Slice.framed_thick_generated_inside31 (algebraMap k (R k I))
    (PointRecovery.point C.hb) X

theorem originalWholeIn_atGenerator_bij31 (H : Hoch.Standard.{u,v} k) :
    (C.atGenerator H.panels).run.Bij :=
  H.dense (algebraMap k (R k I)) (PointRecovery.point C.hb)
    C.wholeIn C.whole_total rfl

theorem originalWholeIn_atGenerator_readClass31 (H : Hoch.Standard.{u,v} k)
    (x : Table.Walk.Cycle C.geometry.dg 0) :
    (C.atGenerator H.panels).run.run (-1) ((H.panels.large.atCat C.geometry).cls x) =
      (H.panels.small.atCat (solo (ordinaryAlgebra b))).cls (Cycle.restrict C.whole_total x) :=
  (C.atGenerator H.panels).induces x

#print axioms originalWholeIn_generates_inside31
#print axioms originalWholeIn_atGenerator_bij31
#print axioms originalWholeIn_atGenerator_readClass31
end HigherReconstruction.Characteristic.K.Axis.MatrixBar.FirstJet.Chart
