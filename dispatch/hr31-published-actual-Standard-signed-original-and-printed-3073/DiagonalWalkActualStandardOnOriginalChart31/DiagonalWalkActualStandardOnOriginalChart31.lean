import HigherReconstruction.DiagonalWalkActualStandardFromPublished31
import HigherReconstruction.DiagonalPaintAtlas

/-! Put the above Standard on the *unchanged* two printed charts.
The left/right original frames and the original dg Route are preserved. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.Axis.MatrixBar.FirstJet.Chart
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
open FormalCoordinateErasure FormalSeriesPartial
open PointRecovery PointRecovery.Morita PointRecovery.Morita.Hoch DiagonalPowerBoxes Hyper
open Characteristic.Upper (Endk Retract)
open PointRecovery.Morita.Table.Walk
universe u v w z
variable {k : Type u} {I I' : Type v} [Field k] [CharZero k]
  [Fintype I] [DecidableEq I] [Fintype I'] [DecidableEq I']
  {b : I → P k I} {T : Finset I} {b' : I' → P k I'} {T' : Finset I'}
  (C : Chart T b) (C' : Chart T' b')
set_option maxHeartbeats 2500000
set_option maxRecDepth 6200
set_option synthInstance.maxHeartbeats 125000

variable {J : Type w} {J' : Type z} [Fintype J] [Fintype J']
  {y d : J → I} {y' d' : J' → I'} {a : Option I} {a' : Option I'}
  (B : Blocks T b y d) (B' : Blocks T' b' y' d')
variable (Js : ∀ D : Category.{u,max u v,0} k, LiteralLowenSuspendedQuiverJacobi31 D.dg)
  (Jl : ∀ D : Category.{u,max u v,(max u v)+1} k, LiteralLowenSuspendedQuiverJacobi31 D.dg)
  (Ks : OrdinaryKellerGraphLaw31.{u,v,0} k) (Kl : OrdinaryKellerGraphLaw31.{u,v,(max u v)+1} k)
  (Ka : LiteralKellerOrdinaryAcrossRight31.{u,v,(max u v)+1} k)
  (Kd : LiteralKellerOrdinarySplitGeneration31.{u,v} k)

include Js Jl Ks Kl Ka Kd in
theorem proposition25_fromPublished31
    (nF : PointRecovery.Corner.Normal a y d b)
    (nG : PointRecovery.Corner.Normal a' y' d' b')
    (G : Route C.geometry C'.geometry) :
    Zigzag (B.ordinaryP C.ad (fun _ => false)).algebra
      (B'.ordinaryP C'.ad (fun _ => false)).algebra :=
  C.proposition25_uniform C' B B'
    (actualWalkStandardFromPublished31.{u,v} Js Jl Ks Kl Ka Kd).uniform nF nG G

#print axioms proposition25_fromPublished31
end HigherReconstruction.Characteristic.K.Axis.MatrixBar.FirstJet.Chart
end
