import HigherReconstruction.HHBarSmithFiltered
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
## Smith handoff (arXiv:1910.01096v3)

RightMinimal for the chosen target uses its actual cohomology product
in the exterior-generator coordinates of a Koszul minimal model when h∈m³.
The existence of that model, and Smith's classification, are external at
this interface.  No morphism of the period or Clifford extensions is input.
-/

namespace Palette
variable {T S : Palette k I} {m : List T.S → Letters k T.S}
    {r : List S.S → Letters k S.S}

/-- Only the consequences of the local Smith isomorphism needed here. -/
structure Local (T S : Palette k I) (μ : List T.S → Letters k T.S)
    (r : List S.S → Letters k S.S) where
  f : List T.S → Letters k S.S
  parity : Unfold.Parity T.g S.g 0 f
  bij : Function.Bijective (unary f)
  morphism : Smith.Eq4 T.g S.g μ r f

/-- Explicit phase-one input. The target r is a *specified* right-convention
Koszul minimal model, not chosen by this assertion. Smith Theorem 3, Remark
1.26 and Corollary 3.10, retaining only bijectivity at unary order. -/
def Classification (T S : Palette k I) (r : List S.S → Letters k S.S)
    (h : MvPowerSeries I k) : Prop :=
  ∀ μ : List T.S → Letters k T.S, T.Super μ → T.Potential μ h → Nonempty (Local T S μ r)

def localNode (A : T.Super (Smith.adjust T.g m)) (B : S.RightMinimal r)
    (C : Unfold.Parity S.g S.g 1 r) (f : Local T S (Smith.adjust T.g m) r) : Node k I where
  src := T
  tgt := S
  m := m
  r := Smith.adjust S.g r
  f := f.f
  mmin := (T.right_minimal m).mp A.minimal
  rmin := (S.right_minimal _).mp (by rw [Smith.invol]; exact B)
  mg := by simpa only [Smith.invol] using Smith.adjusted A.grade
  rg := Smith.adjusted C
  fg := f.parity
  iso := f.bij
  sq := (Smith.eq2 (by simpa only [Smith.invol] using Smith.adjusted A.grade)).mp A.stasheff
  chain := (Smith.eq4 f.parity).mp (by rw [Smith.invol]; exact f.morphism)

theorem comparison {h : MvPowerSeries I k} (A : T.Super (Smith.adjust T.g m))
    (disc : T.Potential m (-h)) (B : S.RightMinimal r) (C : Unfold.Parity S.g S.g 1 r)
    (smith : T.Classification S r h) :
    ∃ f : Local T S (Smith.adjust T.g m) r,
      let M := localNode A B C f
      M.even.f₁.e (U k I) = U k I ∧ M.odd.f₁.e (Clifford.Q k I) = Clifford.Q k I := by
  obtain ⟨f⟩ := smith _ A ((T.opposite_disc _ _).mpr disc)
  let M := localNode A B C f
  exact ⟨f,M.local_period,M.local_q⟩

end Palette

#print axioms Palette.localNode
#print axioms Palette.comparison
end Monomial
end Unary
end HExt
end HigherReconstruction.Characteristic.K
