import HigherReconstruction.HHBarAtOneQuasi
import HigherReconstruction.HHBarKoszulZigzag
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

/-! The former two-step comparison remains available, but it can
now be instantiated from the literal matrices in Smith §2.3. The
following source record makes no *target* choices at all. -/
namespace Graph

structure SourceData (k : Type u) (I : Type v)
    [Field k] [Fintype I] [DecidableEq I] [CharZero k] where
  T : Palette k I
  h : MvPowerSeries I k
  cubic : h ∈ IsLocalRing.maximalIdeal (MvPowerSeries I k)^3
  N : Network T
  normalized : N.HKR₁ h

namespace Angular.Spec
universe z
variable {K : Type z} [Field K] (X : Spec k I K)
  {b : I → MvPowerSeries I k}

structure AtOne (b : I → MvPowerSeries I k) where
  split : Splits X.h b
  map : KoszulModel.ToKoszul b X.S.g X.r

def AtOne.toAtKoszul {X : Spec k I K} (U : X.AtOne b) : X.AtKoszul b :=
  ⟨U.split,U.map.toSmithMap⟩

theorem AtOne.onWords {X : Spec k I K} (U : X.AtOne b) (w : List X.S.S) :
    KoszulModel.matrices k I (U.toAtKoszul.map.f w) = U.map.F w :=
  U.map.coefficient w

def source : SourceData k I := ⟨X.T,X.h,X.cubic,X.N,Star.first_normalized _ _ _⟩

end Angular.Spec

namespace SourceData
variable (X : SourceData k I)
abbrev m := X.N.m
abbrev right := Smith.adjust X.T.g X.m
abbrev Square := (insertionBar X.T.g X.m).comp (insertionBar X.T.g X.m) = 0
abbrev unfolded (d : Bool) := Unfold.lift d X.T.g X.T.g 1 X.m
abbrev weights (d : Bool) := Unfold.wt d X.T.g

theorem valid (s : X.Square) :
    X.right [] = 0 ∧ X.T.Super X.right ∧ X.T.Potential X.right X.h := by
  refine ⟨?_,X.N.super s,(X.N.potentials X.cubic X.normalized).2⟩
  have e : X.m [] = 0 := vanish _ (w:=[]) (by simp)
  rw [right,Smith.adjust,e,smul_zero]

theorem m_sq : X.h ∈ IsLocalRing.maximalIdeal (MvPowerSeries I k)^2 :=
  Ideal.pow_le_pow_right (by decide : 2 ≤ 3) X.cubic

theorem compatible {b : I → MvPowerSeries I k} (hb : Splits X.h b) :
    (∀ i, constantCoeff (b i) = 0) ∧
    CompletedDiagonalOperators.parity (KoszulModel.smithD b) = -KoszulModel.smithD b ∧
    KoszulModel.smithD b * KoszulModel.smithD b = CompletedDiagonalOperators.scalar X.h :=
  let e := KoszulModel.smithD_compatible hb X.m_sq
  ⟨e.1,e.2.1,e.2.2.1⟩

end SourceData
end Graph

#print axioms Graph.Angular.Spec.AtOne.toAtKoszul
#print axioms Graph.Angular.Spec.AtOne.onWords
#print axioms Graph.SourceData.valid
#print axioms Graph.SourceData.compatible
end Monomial
end Unary
end HExt
end HigherReconstruction.Characteristic.K
