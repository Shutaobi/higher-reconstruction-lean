import HigherReconstruction.DiagonalBRTVCubicWord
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
abbrev omitSet : Finset (Fin 4) := Finset.univ.erase 0
def s₁ : omitSet := ⟨1, by decide⟩
def s₂ : omitSet := ⟨2, by decide⟩
def s₃ : omitSet := ⟨3, by decide⟩
def f (k : Type*) [Field k] : P k (Fin 4) := (X 0)^2
def data (k : Type*) [Field k] (i : Fin 4) : P k (Fin 4) := if i = 0 then X 0 else 0

variable (k : Type u) [Field k]

theorem decomposition : Splits (f k) (data k) := by
  unfold Splits
  rw [Finset.sum_eq_single 0]
  · simp [data,f,pow_two]
  · intro i _ hi; rw [data,if_neg hi,mul_zero]
  · simp

theorem zero : ∀ r, constantCoeff (data k r) = 0 := by
  intro r
  rw [data]
  split <;> simp

theorem adapted : Adapted omitSet (data k) := by
  have q : adapt omitSet (data k) = data k := by
    funext i
    by_cases h : i = 0
    · subst i
      simp [adapt,data,FormalCoordinateErasure.erase_X,omitSet]
    · simp [adapt,data,h]
  have g := HigherReconstruction.Characteristic.K.adapted omitSet (data k)
  rwa [q] at g

#print axioms decomposition
#print axioms adapted
end Four

end CubicTest
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
end
