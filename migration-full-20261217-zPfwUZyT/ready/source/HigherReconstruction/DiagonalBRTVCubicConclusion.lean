import HigherReconstruction.DiagonalBRTVCubicRoof
import HigherReconstruction.DiagonalBRTVCubicFour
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


namespace Four
variable (k : Type u) [Field k] [CharZero k]
local notation "φ" => (algebraMap k (R k (Fin 4)))
local notation "P₀" => (PointRecovery.point (decomposition k))
local notation "T₀" => (Cones.Thick φ P₀)
local notation "𝒞" => (framed φ T₀)
local notation "F₀" => (Concrete.leftIn (decomposition k) (adapted k))
local notation "F₁" => (Concrete.rightIn (decomposition k) 1 (adapted k)
  (cubic (i:=s₁) (j:=s₂) (l:=s₃)) grade)
local notation "A" => (Morita.scalar φ T₀ (X (1:Fin 4)))

/-- The support category of x² over k[[x,s₁,s₂,s₃]]: a strict
dg Morita roof with both ends generating, but one and the same
coordinate s₁ acts by zero at the first generator and by a nonzero
class at the other generator. -/
theorem control :
    (∀ x, (𝒞).dg.Hull ((F₀).obj ()) x) ∧
    (∀ x, (𝒞).dg.Hull ((F₁).obj ()) x) ∧
    (A).val ((F₀).obj ()) = 0 ∧ (A).val ((F₁).obj ()) ≠ 0 := by
  obtain ⟨_,_,a,b⟩ := Concrete.roof (decomposition k) 1 (adapted k)
    (cubic (i:=s₁) (j:=s₂) (l:=s₃)) grade
  exact ⟨a,b,coordinate_changes (decomposition k) (adapted k) s₁ s₂ s₃
    (by decide) (by decide) (by decide) (zero k)⟩

#print axioms control
end Four

end CubicTest
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
end
