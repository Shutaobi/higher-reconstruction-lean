import HigherReconstruction.HHBarStarRows
import HigherReconstruction.HHBarDiscLocal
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

/-! The normalized first Taylor component as a finite list of genuine
one-vertex summands at each positive arity ≥ 3. -/

namespace Graph.Star
variable (T : Palette k I) (C : Twists T) (h : MvPowerSeries I k) {j : ℕ}

abbrev Label (I : Type*) [Fintype I] [DecidableEq I] (j : ℕ) :=
  ↥(Smith.layer I j) × Equiv.Perm (Fin j)

def entry (hj : 3 ≤ j) (a : Label I j) :=
  node T C (Smith.representative a.1 ∘ a.2) hj (-(MvPowerSeries.coeff a.1.val h))

def nodes (hj : 3 ≤ j) : List (Summand T) :=
  (Finset.univ : Finset (Label I j)).toList.map (entry T C h hj)

theorem one (hj : 3 ≤ j) (G : Summand T) (e : G ∈ nodes T C h hj) :
    G.shape.valence.length = 1 := by
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp e
  rfl

theorem only (hj : 3 ≤ j) :
    singles (nodes T C h hj) = nodes T C h hj := by
  apply List.filter_eq_self.mpr
  intro G e
  exact beq_iff_eq.mpr (one T C h hj G e)

theorem nodes_gens (hj : 3 ≤ j) (v : List I) :
    correction (nodes T C h hj) (v.map T.gen) = first T h j (v.map T.gen) := by
  rw [correction,nodes,List.map_map,Finset.sum_map_toList,Fintype.sum_prod_type,first]
  apply Finset.sum_congr rfl
  intro d _
  rw [symmetrized,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  exact node_gens T C (Smith.representative d ∘ σ) hj _ v

end Graph.Star

#print axioms Graph.Star.only
#print axioms Graph.Star.nodes_gens
end Monomial
end Unary
end HExt
end HigherReconstruction.Characteristic.K
