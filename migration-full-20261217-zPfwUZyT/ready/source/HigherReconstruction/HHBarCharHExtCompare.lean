import HigherReconstruction.HHBarCharHExtClassified
noncomputable section
namespace HigherReconstruction.Characteristic.K
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar DiagonalTower DiagonalOrdinary
open DiagonalRight DiagonalPhi DiagonalTensor DiagonalDGA DiagonalComparison
  DiagonalClasses DiagonalEnd DiagonalResidue DiagonalAction
open CompletedMixedCoordinates CorrectedCycleLifts CompletedDiagonalCliffordMap
open CompletedDiagonalSymbol CompletedDiagonalEquiv EndDiagonalTwoSymbols CorrectedLiftProduct
  KoszulExteriorCone
open FormalCoordinateErasure FormalSeriesPartial DiagonalRegularCoefficients
open Axis.Hyper
namespace HExt

universe u v w
variable {k : Type u} {I : Type v} {J : Type w} [Field k] [Fintype I] [DecidableEq I]
    {b : I → P k I} {F : P k I} {n p q : ℤ}
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 125000
set_option linter.unusedSectionVars false
variable {R : Type*} [CommRing R]

open Intrinsic Axis.Residual PointRecovery.Morita

def model (b : I → P k I) (e : Bool) : DiagonalDGA.Algebra.{u,max u v} k :=
  match e with
  | false => ordinaryAlgebra b
  | true => Square.algebra b

variable {I' : Type v} [Fintype I'] [DecidableEq I'] {b' : I' → P k I'}

/-- The unmarked dg algebra already knows the number of residual
coordinates and whether there was a single square, including k-linear
quasi-isomorphisms not preserving u. -/
theorem Deep.compare (d : Deep b) (d' : Deep b') (e e' : Bool)
    (z : Zigzag (model b e) (model b' e')) : Fintype.card I = Fintype.card I' ∧ e=e' := by
  cases e <;> cases e'
  · exact d.evenClass.compare d'.evenClass z
  · exact d.evenClass.compare d'.oddClass z
  · exact d.oddClass.compare d'.evenClass z
  · exact d.oddClass.compare d'.oddClass z

#print axioms Deep.compare
end HExt
end HigherReconstruction.Characteristic.K
