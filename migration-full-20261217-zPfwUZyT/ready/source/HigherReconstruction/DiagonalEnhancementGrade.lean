import HigherReconstruction.DiagonalEnhancementFramed
import HigherReconstruction.DiagonalFibreRecognition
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
set_option maxHeartbeats 120000
set_option synthInstance.maxHeartbeats 125000
open FormalCoordinateErasure FormalSeriesPartial

open DiagonalPowerBoxes PointRecovery PointRecovery.Morita Hyper
open Characteristic.Upper (op Ar Endk)
open ExteriorCoordinates
open Polys
namespace AdaptedPair
variable [CharZero k] {F : P k I} (hb : Splits F b) (M : Omission T b)
    (s t l : k) {n m i j : ℤ}
set_option maxRecDepth 4500


abbrev obj := (Differential.changed hb M s).object
local notation "𝒯" => model (algebraMap k (R k I)) (obj hb M)

def grade (n : ℤ) :
    (M.full s t).X n ≃ₗ[k] ((𝒯).hom s t).X n :=
  (Differential.changed hb M s).grading b n

theorem grade_d (x : (M.full s t).X n) :
    ((𝒯).hom s t).d n (grade hb M s t n x) = grade hb M s t (n+1) ((M.full s t).d n x) := by
  apply Subtype.ext
  apply LinearMap.ext
  intro v
  change ((hom (obj hb M s).obj (obj hb M t).obj).d n (grade hb M s t n x)).val v =
    M.df s t x.val v
  rw [hom_apply,Omission.df,mixed_apply,parity_twist _ _ x.property]
  unfold DiagonalWeights.twist
  split <;> rfl


def move : Chain (M.full s t) ((𝒯).hom s t) where
  app n := (grade hb M s t n).toLinearMap
  comm _ := grade_d hb M s t

theorem move_cover : Cover (move hb M s t) where
  onto n := (grade hb M s t n).surjective
  acyclic n x _ e := by
    have h : x = 0 := (grade hb M s t (n+1)).injective (e.trans (map_zero (grade hb M s t (n+1))).symm)
    exact ⟨0,by rw [map_zero,h],map_zero _⟩

def incl := (move hb M s t).comp (M.inclusion s t)

theorem incl_quasi : Quasi (incl hb M s t) :=
  (move_cover hb M s t).quasi.comp (M.quasi s t)

#print axioms grade_d
#print axioms incl_quasi
end AdaptedPair
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
end
