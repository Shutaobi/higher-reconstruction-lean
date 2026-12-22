import HigherReconstruction.HHBarAngularData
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
A local chart before choosing any isomorphism. The model array r is the
specified right-convention minimal model in the target palette. There is
no prescribed relation to the source array except the external Smith
theorem when it is explicitly requested.
-/

namespace Graph.Angular
universe z z'

structure Spec (k : Type u) (I : Type v) (K : Type z)
    [Field k] [Fintype I] [DecidableEq I] [CharZero k] [Field K] where
  T : Palette k I
  S : Palette k I
  h : MvPowerSeries I k
  cubic : h ∈ IsLocalRing.maximalIdeal (MvPowerSeries I k)^3
  twist : Star.Twists T
  terms : ℕ → List (Data K T)
  r : List S.S → Letters k S.S
  binary : S.RightMinimal r
  grade : Unfold.Parity S.g S.g 1 r

namespace Spec
variable {K : Type z} [Field K] (A : Spec k I K)

abbrev N := Star.network A.twist A.h (network A.terms)

abbrev m := A.N.m

abbrev Square := (insertionBar A.T.g A.m).comp (insertionBar A.T.g A.m) = 0

abbrev Classify := A.T.Classification A.S A.r A.h

abbrev rolled (d : Bool) := Unfold.lift d A.S.g A.S.g 1 (Smith.adjust A.S.g A.r)

abbrev unfolded (d : Bool) := Unfold.lift d A.T.g A.T.g 1 A.m

theorem potentials :
    A.T.Potential A.m (-A.h) ∧ A.T.Potential (Smith.adjust A.T.g A.m) A.h :=
  Star.compute A.twist A.h (network A.terms) A.cubic

theorem filtered (s : A.Square) : A.T.Super (Smith.adjust A.T.g A.m) :=
  A.N.super s

/-- This choice needs the supplied classification theorem, but the two
disc calculations directly above do not. -/
def comparison (s : A.Square) (c : A.Classify) :=
  Classical.choice (c _ (A.filtered s) A.potentials.2)

def point (s : A.Square) (c : A.Classify) : Node k I :=
  Palette.localNode (A.filtered s) A.binary A.grade (A.comparison s c)

theorem pointwise (s : A.Square) (c : A.Classify) (d : Bool) :
    let M := A.point s c
    M.quant d = A.unfolded d ∧ M.model d = A.rolled d ∧
    M.even.f₁.e (U k I) = U k I ∧ M.odd.f₁.e (Clifford.Q k I) = Clifford.Q k I :=
  ⟨rfl,rfl,(A.point s c).local_period,(A.point s c).local_q⟩

end Spec
end Graph.Angular

#print axioms Graph.Angular.Spec.potentials
#print axioms Graph.Angular.Spec.filtered
#print axioms Graph.Angular.Spec.pointwise
end Monomial
end Unary
end HExt
end HigherReconstruction.Characteristic.K
