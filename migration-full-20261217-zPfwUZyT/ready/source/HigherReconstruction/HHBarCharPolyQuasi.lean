import HigherReconstruction.HHBarCharPolyNormal
import HigherReconstruction.HHBarCharFibres

/-!
Polynomial inclusion and fibre comparison, with the actual k[t]-linear
morphism complexes. The reduction proof never completes in t.
-/
noncomputable section
namespace HigherReconstruction.Characteristic.K
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar DiagonalTower DiagonalOrdinary

universe u v w
variable {k : Type u} {I : Type v} {J : Type w} [Field k] [Fintype I] [DecidableEq I]
    {b : I → P k I}
open DiagonalRight DiagonalPhi DiagonalTensor DiagonalDGA DiagonalComparison
  DiagonalClasses DiagonalEnd DiagonalResidue DiagonalAction
open CompletedMixedCoordinates CorrectedCycleLifts CompletedDiagonalCliffordMap
variable {F : P k I} {n : ℤ}
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 125000
open CompletedDiagonalSymbol CompletedDiagonalEquiv EndDiagonalTwoSymbols CorrectedLiftProduct
  KoszulExteriorCone
variable {T : Finset I}
open FormalCoordinateErasure FormalSeriesPartial

open DiagonalRegularCoefficients
namespace Axis

open Polys


abbrev polySpace (k : Type*) [Field k] (S : Finset I) (n : ℤ) := Polys.sub (space k S n)

def identify (k : Type*) [Field k] [Infinite k] (S : Finset I) (n : ℤ) :
    PolynomialModule k (space k S n) ≃ₗ[Polynomial k] polySpace k S n :=
  Polys.polynomial _

namespace Omission
variable (M : Omission T b) (i j : Bool) [CharZero k]

theorem poly_closed {S : Finset I} (h : S ⊆ T) (n : ℤ) (x : k → ordinary k I)
    (hx : x ∈ polySpace k S n) : M.polyD i j x ∈ polySpace k S (n+1) := M.polyD_good i j h hx

abbrev morphisms (S : Finset I) (h : S ⊆ T) :=
  Strata.chain (M.polyD i j) (M.polyD_sq i j) (polySpace k S) (M.poly_closed i j h)

abbrev reducedP := M.morphisms i j T (Finset.Subset.refl T)
abbrev fullP := M.morphisms i j ∅ (Finset.empty_subset T)

def includeP : DiagonalTower.Chain (M.reducedP i j) (M.fullP i j) :=
  Strata.incl (M.polyD i j) (M.polyD_sq i j) (polySpace k T) (polySpace k ∅)
    (M.poly_closed i j (Finset.Subset.refl T)) (M.poly_closed i j (Finset.empty_subset T))
    (fun _ _ h => spread_mono (Finset.empty_subset T) h)

theorem quasiP : DiagonalTower.Quasi (M.includeP i j) := by
  apply Strata.quasi
  intro n x hx
  exact M.poly_normal i j hx

theorem pointwise {n : ℤ} (x : (M.reducedP i j).X n) (t : k) :
    ((M.reducedP i j).d n x).val t =
      mixed (M.W.T (Cubic.atObj (parameter I t) j)) (M.W.T (Cubic.atObj (parameter I t) i))
        (x.val t) := by
  rw [← time_param,← time_param]
  rfl

theorem diagonal {n : ℤ} (x : (M.reducedP i i).X n) (t : k) :
    ((M.reducedP i i).d n x).val t = delta (D b) (x.val t) :=
  M.untwisted (time i t) (n:=n) (x.property.2 t)

theorem all_four :
    (∀ i j : Bool, DiagonalTower.Quasi (M.includeP i j)) ∧
      (∀ s t : k, DiagonalTower.Quasi (M.inclusion s t)) :=
  ⟨fun a b => M.quasiP a b,fun s t => M.quasi s t⟩

#print axioms quasiP
#print axioms pointwise
#print axioms diagonal
#print axioms all_four
end Omission
end Axis
end HigherReconstruction.Characteristic.K
