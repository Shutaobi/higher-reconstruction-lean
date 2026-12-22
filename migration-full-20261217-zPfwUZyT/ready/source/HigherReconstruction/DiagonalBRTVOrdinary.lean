import HigherReconstruction.DiagonalBRTVEntryFormula
import HigherReconstruction.DiagonalBRTVEntryModel
import HigherReconstruction.DiagonalBRTVEnhanced
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open DiagonalMixed CompletedDiagonalFormal CompletedDiagonalSpecialization DiagonalOrdinary DiagonalExterior
open FormalCoordinateErasure DiagonalCurved DiagonalRect DiagonalWeights DiagonalTower
open PointRecovery PointRecovery.Morita DiagonalRight
open HigherReconstruction.Periodic (Cat)
open Axis.MatrixBar.FirstJet
universe u v w a d
variable {k : Type u} [Field k] {I : Type u} {J : Type w} [Fintype I] [DecidableEq I]
    [Fintype J] {R : Type u} [CommRing R] [Algebra k R] {F : P k I}
set_option maxHeartbeats 750000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 160000
namespace BRTV


variable [IsLocalRing R]
    {O : Type (u+1)} {L : Cat.{u} O} [Cat.Enriched k L] {Z : Cat.DG k L} {K : O}
    {s : Fibre k R F} {b : I → P k I}

/-- Use the literal finite parity-matrix model, not an additional
choice of an embedding into an unspecified completed model. -/
def ordinary (F : P k I) : Matrices F where
  model := Z2.literal (algebraMap k (P k I)) F
  includeFree := Z2.entryMap (algebraMap k (P k I)) F
  dense := Z2.entry_dense (algebraMap k (P k I))

namespace Source
variable [CharZero k] (A : Split k I J)

theorem ordinary_complete :
    Table.Karoubi.closed (ordinary A.normalized.potential).model.dg :=
  Z2.entry_closed (algebraMap k (P k I)) (splitClosed A)

#print axioms ordinary
#print axioms ordinary_complete
end Source
end BRTV
end HigherReconstruction.Characteristic.K.HExt.Polar
end
