import HigherReconstruction.HHBarDiscExtract
import HigherReconstruction.HHBarDiscResult
import HigherReconstruction.HHBarDiscStar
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

/-!
## Local graph-to-Smith implication

HKR₁ below is the explicit *one-vertex normalization* of the graph Taylor
map. It does not assert the whole disc or the vanishing of any multi-vertex
coefficient. Neither analytic formality nor the classification theorem
is proved by assuming their downstream conclusion.
-/

namespace Graph.Network
variable {T S : Palette k I} (N : Network T)
    {h : MvPowerSeries I k} {r : List S.S → Letters k S.S}

def HKR₁ (h : MvPowerSeries I k) : Prop :=
  ∀ v : List I, 3 ≤ v.length →
    correction (singles (N.terms v.length)) (v.map T.gen) =
    first T h v.length (v.map T.gen)

theorem repeated_first (e : N.HKR₁ h) : T.OrderedFirst N.m h := by
  intro α a
  let d : ↥(Smith.layer I α.degree) := ⟨α,Smith.in_layer.mpr rfl⟩
  refine ⟨Smith.representative d,Smith.represents d,?_⟩
  intro v hv
  have l : 3 ≤ (List.ofFn v).length := by rw [List.length_ofFn]; exact a
  rw [only_at _ _ l,e _ l,List.length_ofFn]
  exact first_gens T h d v hv

theorem potentials (c : h ∈ IsLocalRing.maximalIdeal (MvPowerSeries I k) ^ 3)
    (e : N.HKR₁ h) : T.Potential N.m (-h) ∧ T.Potential (Smith.adjust T.g N.m) h := by
  have l := T.disc_left N.minimal c (N.repeated_first e)
  exact ⟨l,(T.opposite_disc _ _).mpr l⟩

theorem local_equivalence (c : h ∈ IsLocalRing.maximalIdeal (MvPowerSeries I k) ^ 3)
    (e : N.HKR₁ h) (sq : (insertionBar T.g N.m).comp (insertionBar T.g N.m) = 0)
    (B : S.RightMinimal r) (C : Unfold.Parity S.g S.g 1 r)
    (smith : T.Classification S r h) :
    ∃ f : Palette.Local T S (Smith.adjust T.g N.m) r,
      let M := Palette.localNode (N.super sq) B C f
      M.even.f₁.e (U k I) = U k I ∧ M.odd.f₁.e (Clifford.Q k I) = Clifford.Q k I :=
  Palette.comparison (N.super sq) (N.potentials c e).1 B C smith

end Graph.Network

#print axioms Graph.Network.repeated_first
#print axioms Graph.Network.potentials
#print axioms Graph.Network.local_equivalence
end Monomial
end Unary
end HExt
end HigherReconstruction.Characteristic.K
