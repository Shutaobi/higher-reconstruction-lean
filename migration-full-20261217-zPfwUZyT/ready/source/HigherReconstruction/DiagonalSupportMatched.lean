import HigherReconstruction.DiagonalSupportSpecialize
noncomputable section
namespace HigherReconstruction.Characteristic.K.Axis.MatrixBar
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar DiagonalTower DiagonalOrdinary
open DiagonalRight DiagonalPhi DiagonalTensor DiagonalDGA DiagonalComparison
  DiagonalClasses DiagonalEnd DiagonalResidue DiagonalAction
open CompletedMixedCoordinates CorrectedCycleLifts CompletedDiagonalCliffordMap
open CompletedDiagonalSymbol CompletedDiagonalEquiv EndDiagonalTwoSymbols CorrectedLiftProduct
  KoszulExteriorCone DiagonalRegularCoefficients
open BarTriangular BarCoderivation BarDesuspension HHBarMap
open DiagonalBar (Frame)
universe u v
variable {k : Type u} {I : Type v} [Field k] [Fintype I] [DecidableEq I]
    {b : I → P k I} {T : Finset I} {F : P k I} {p q : ℤ}
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 125000
open FormalCoordinateErasure FormalSeriesPartial

open DiagonalPowerBoxes PointRecovery PointRecovery.Morita Hyper
open Characteristic.Upper (op Ar Endk)
open ExteriorCoordinates
open Polys
namespace Concrete
open Family
open HigherReconstruction.Characteristic.Envelope (Twist)
open HigherReconstruction.Characteristic.Envelope.Twist (Perturb)
variable [CharZero k] (hb : Splits F b) (M : Omission T b) (t : k)
    {u v : End k I} {S : Finset I} (h : S ⊆ T)
    {a d : k → ordinary k I}
set_option maxRecDepth 4500


variable {M h} {Y Z : Twist (base M h)} (H : Perturb Y Z a d)
include H

theorem operation :
    (atParam hb M t h Z).op = (atParam hb M t h Y).op + a t * d t := by
  have r : Z.w t = Y.w t + a t*d t := congrFun H.2.2.2.2.2.2.2.2.2 t
  change D b + Z.w t = D b + Y.w t + a t*d t
  rw [r,add_assoc]

theorem common : (shift hb t H).object = (atParam hb M t h Z).object := by
  let op := (atParam hb M t h Y).op + a t * d t
  have e : (atParam hb M t h Z).op = op := operation hb t H
  have g : wt 1 op := e ▸ (atParam hb M t h Z).grade
  have p : op * op = CompletedDiagonalOperators.scalar (curvature F) := by
    rw [← e]
    exact (atParam hb M t h Z).square
  let q : Differential F := ⟨op,g,p⟩
  rw [same (atParam hb M t h Z) q e]
  rfl

theorem step {K : Probe (R k I) (curvature F)}
    (hz : Cones.Generated K (atParam hb M t h Y).object) :
    Cones.Generated K (atParam hb M t h Z).object := by
  rw [← common hb t H]
  exact (shift hb t H).step hz
#print axioms common
#print axioms step
end Concrete
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
end
