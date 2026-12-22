import HigherReconstruction.HHBarCharHExtCompare
import HigherReconstruction.HHBarCharHExtDeep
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

end HExt

namespace Axis.Residual.Layout
open HExt PointRecovery.Morita PointRecovery.Corner
variable {k : Type*} {I J : Type*} [Field k] [Fintype I] [DecidableEq I] [Fintype J]
    {b : I → P k I} {F : P k I} {T : Finset I} {y w : J → I} {o : Option I}
    {B : Blocks T b y w} [CharZero k]
    (L : Layout B o) (sq : o.isSome = true → ∃ a : k, a*a = -1)
    (ad : Adapted T b) (hb : Splits F b)
include L sq

theorem modelCorner :
    Zigzag (model (simple b y w o) o.isSome) (B.ordinaryP ad (fun _ => false)).algebra := by
  cases o with
  | none => exact Zigzag.right _ (L.ordinaryCorner_quasi ad)
  | some i =>
    obtain ⟨a,h⟩ := sq rfl
    exact Zigzag.right _ (L.squareCorner_quasi h ad)

include ad in
theorem modelPrimitive :
    Zigzag (model (simple b y w o) o.isSome)
      (Upper.Endk (algebraMap k (DiagonalPowerBoxes.R k I)) (B.primitive hb)) := by
  cases o with
  | none => exact Zigzag.right _ (L.ordinaryPrimitive_quasi ad hb)
  | some i =>
    obtain ⟨a,h⟩ := sq rfl
    exact Zigzag.right _ (L.squarePrimitive_quasi h ad hb)

#print axioms modelCorner
#print axioms modelPrimitive
end Axis.Residual.Layout
namespace HExt
end HExt
end HigherReconstruction.Characteristic.K
