import HigherReconstruction.HHBarAngularTop
import HigherReconstruction.HHBarStarNormalized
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

open Intrinsic
namespace Unary
universe w'
variable {X Y : Type*} [Ring X] [Ring Y] [Module k X] [Module k Y]
    {a b c : ℕ} {x y z : X}
set_option linter.unusedSectionVars false

open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarDesuspension
  HigherReconstruction.HHBarMap HigherReconstruction.BarMarked
open HigherReconstruction.Characteristic.Unfold
namespace Monomial
variable [CharZero k]

/-! A rank-based replacement for the angular weight condition.
The actual geometric hypothesis retained is pullback of the top form upon
forgetting a missed external vertex; no vanishing of its weight is supplied.
The integral need only send the zero function to zero. -/
namespace Graph.Angular
universe z δ
variable {K : Type z} [Field K] {T : Palette k I}

structure Data (K : Type z) [Field K] (T : Palette k I) where
  shape : Smith.Profile I
  X : Type δ
  form : X → Alt K shape.valence.sum shape.valence.sum
  forget : ∀ s ∈ shape.external, s = [] → ∀ x, Descends (form x)
  integrate : (X → K) → K
  empty : integrate 0 = 0
  scalar : K →+* k
  coefficient : List T.S → k

namespace Data
variable (D : Data K T)

def top (x : D.X) : K := D.form x (fun i => Pi.single i 1)

def value (w : List T.S) : k :=
  D.scalar (D.integrate D.top) * D.coefficient w

theorem missed (s : List I) (e : s ∈ D.shape.external) (r : s = []) (w : List T.S) :
    D.value w = 0 := by
  have z : D.top = 0 := by
    funext x
    rw [top,top_vanish (dimension_positive D.shape) _ (D.forget s e r x),
      AlternatingMap.zero_apply]
    rfl
  rw [value,z,D.empty,map_zero,zero_mul]

def asTerm : Summand T := ⟨D.shape,D.value,D.missed⟩

end Data

def network (terms : ℕ → List (Data K T)) : Network T :=
  ⟨fun n => (terms n).map Data.asTerm⟩

end Graph.Angular
#print axioms Graph.Angular.Data.missed
#print axioms Graph.Angular.network
end Monomial
end Unary
end HExt
end HigherReconstruction.Characteristic.K
