import HigherReconstruction.HHBarAtOneTerms
import HigherReconstruction.HHBarAtOneEvaluate
import HigherReconstruction.HHBarSmithSum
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


open Axis Axis.Residual DiagonalEnriched
open HigherReconstruction.BarCoderivation (koszulSign)
open HigherReconstruction.BarTriangular (Letters Words word expand)
open HigherReconstruction.HHBarMap (unary unary_single)
open HigherReconstruction.Characteristic.Unfold (Parity Fiber Bucket)
namespace KoszulModel
variable {d : Bool} {x y : ordinary k I}
set_option maxRecDepth 3500
/-! The all-arity equation uses exactly the signed suffix insertion
sites and ordered nonempty consecutive blocks of Smith (4). No basis
or period appears in the target operations of the input equation. -/
open HigherReconstruction.Characteristic.Unfold.Smith (Eq4 eq4_sum suffixAt adjust)
open HigherReconstruction.BarVariation (insertionSites taylor)
open HigherReconstruction.BarTriangular (cuts)
variable {A : Type*} {h : A → ℤ} {m : List A → Letters k A} {f : List A → Plain k I}

def MatrixEq4 (b : I → P k I) (h : A → ℤ) (m : List A → Letters k A)
    (f : List A → Plain k I) : Prop :=
  ∀ w, ((insertionSites w).map fun p => evaluate f (suffixAt h m p)).sum =
    ((cuts w).map fun p => localOp b (p.map f)).sum

theorem eq4_iff (hf : f [] = 0) :
    MatrixEq4 b h m f ↔ Eq4 h g m (adjust g (raw b)) (coordinates f) := by
  rw [eq4_sum]
  unfold MatrixEq4
  apply forall_congr'
  intro w
  rw [← (matrices k I).injective.eq_iff]
  have pr := proj_right f b
  simp only [Function.comp_def] at pr
  simp only [map_list_sum,List.map_map,Function.comp_def,proj_left f hf,pr]

#print axioms MatrixEq4
#print axioms eq4_iff
end KoszulModel
end HExt
end HigherReconstruction.Characteristic.K
