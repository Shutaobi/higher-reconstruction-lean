import HigherReconstruction.DiagonalBRTVCubicEffect
import HigherReconstruction.DiagonalBRTVCubicScalar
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
namespace CubicTest
variable {i j l : T}
set_option maxRecDepth 4500


variable [CharZero k] (hb : Splits F b) (ad : Adapted T b) (i j l : T)
local notation "φ" => (algebraMap k (R k I))
local notation "P₀" => (PointRecovery.point hb)
local notation "T₀" => (Cones.Thick φ P₀)
local notation "F₀" => (Concrete.leftIn hb ad)
local notation "F₁" => (Concrete.rightIn hb 1 ad (cubic (i:=i) (j:=j) (l:=l)) grade)
local notation "A" => (Morita.scalar φ T₀ (X (Subtype.val i)))

theorem coordinate_changes (h : i ≠ j) (a : i ≠ l) (g : j ≠ l)
    (e : ∀ r, constantCoeff (b r) = 0) :
    (A).val ((F₀).obj ()) = 0 ∧ (A).val ((F₁).obj ()) ≠ 0 :=
  ⟨zero_at_point hb T₀ i.val .start,
    nonzero_at_changed hb (twist ad i j l) 1 T₀ i.val
      ((Concrete.at_deform hb 1 ad (cubic (i:=i) (j:=j) (l:=l)) grade).thick φ)
      (action ad i j l) (literal ad i j l h a) (effect ad i j l g e)⟩

#print axioms coordinate_changes

end CubicTest
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
end
