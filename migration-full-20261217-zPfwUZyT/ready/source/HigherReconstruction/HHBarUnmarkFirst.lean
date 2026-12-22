import HigherReconstruction.HHBarUnmarkCOS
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

/-! The strictification preserves the *whole* extracted linear map
and therefore the actual scalar and GL on both parity presentations.
These lemmas use equality on length one only, not equality of arrows. -/
namespace Graph
section Frames
variable {P : Layers k X} {Q : Layers k Y} {D : Weights P} {E : Weights Q}
    [IsScalarTower k X X] [SMulCommClass k X X]
    [IsScalarTower k Y Y] [SMulCommClass k Y Y]
    {T : Frame D} {R : Frame E} {f g : List T.B → Letters k R.B}
    {s : List T.B → Letters k T.B} {r : List R.B → Letters k R.B}

theorem total_ext {e e' : Total k X Y} (h : e.e = e'.e) : e = e' := by
  cases e
  cases e'
  cases h
  rfl

theorem same_first (a : Taylor.Input T R f s r) (z : Taylor.Input T R g s r)
    (h : ∀ i, f [i] = g [i]) : a.f₁ = z.f₁ := by
  apply total_ext
  have hu : unary f = unary g := congrArg (Finsupp.linearCombination k) (funext h)
  apply LinearEquiv.ext
  intro x
  change R.decode (unary f (T.basis.repr x)) = R.decode (unary g (T.basis.repr x))
  rw [hu]
end Frames

variable [Fintype J] [DecidableEq J]
section Even
variable {T : Frame (evenWeights k I)} {R : Frame (evenWeights k J)}
    {f g : List T.B → Letters k R.B}
    {s : List T.B → Letters k T.B} {r : List R.B → Letters k R.B}

theorem same_even (a : Taylor.Input T R f s r) (z : Taylor.Input T R g s r)
    (h : ∀ i, f [i] = g [i]) : a.even.toStrict = z.even.toStrict := by
  have aux {F G : Total k (Exterior k I) (Exterior k J)}
      (p : ∀ n x, x ∈ piece k I n ↔ F.e x ∈ piece k J n)
      (q : ∀ n x, x ∈ piece k I n ↔ G.e x ∈ piece k J n) (e : F = G) :
      (evenNormal F p).toStrict = (evenNormal G q).toStrict := by subst G; rfl
  exact aux a.respects z.respects (same_first a z h)
end Even

section Odd
variable {T : Frame (oddWeights k I)} {R : Frame (oddWeights k J)}
    {f g : List T.B → Letters k R.B}
    {s : List T.B → Letters k T.B} {r : List R.B → Letters k R.B}

theorem same_odd (a : Taylor.Input T R f s r) (z : Taylor.Input T R g s r)
    (h : ∀ i, f [i] = g [i]) : a.odd.toStrict = z.odd.toStrict := by
  have aux {F G : Total k (Clifford k I) (Clifford k J)}
      (p : ∀ n x, x ∈ Clifford.grade k I n ↔ F.e x ∈ Clifford.grade k J n)
      (q : ∀ n x, x ∈ Clifford.grade k I n ↔ G.e x ∈ Clifford.grade k J n) (e : F = G) :
      (oddNormal F p).toStrict = (oddNormal G q).toStrict := by subst G; rfl
  exact aux a.respects z.respects (same_first a z h)
end Odd
end Graph
#print axioms Graph.same_first
#print axioms Graph.same_even
#print axioms Graph.same_odd
end Monomial
end Unary
end HExt
end HigherReconstruction.Characteristic.K
