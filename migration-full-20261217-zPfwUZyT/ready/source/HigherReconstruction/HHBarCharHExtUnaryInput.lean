import HigherReconstruction.HHBarCharHExtUnaryProduct
import HigherReconstruction.HHBarCharHExtUnaryChange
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
  HigherReconstruction.HHBarMap
namespace Taylor
variable {A B C : Type*} {g : A → ℤ} {h : B → ℤ} {m : List A → Letters k A}
    {r : List B → Letters k B} {f : List A → Letters k B}
variable {P : Layers k X} {Q : Layers k Y} {D : Weights P} {E : Weights Q}
    (T : Frame D) (S : Frame E) (c : List T.B → Letters k S.B)
/-- The fragment of a graded A∞ isomorphism needed below. The binary
coefficients are fixed by the two algebras; the only condition on the
unary matrix besides grading and the full bar equation is bijectivity. -/
structure Input (s : List T.B → Letters k T.B) (t : List S.B → Letters k S.B) : Prop where
  src : Minimal T s
  tgt : Minimal S t
  bij : Function.Bijective (unary c)
  graded : Graded T.g S.g c
  chain : (expand c).comp (insertionBar T.g s) = (insertionBar S.g t).comp (expand c)

namespace Input
variable [IsScalarTower k X X] [SMulCommClass k X X]
    [IsScalarTower k Y Y] [SMulCommClass k Y Y]
    {T S c} {s : List T.B → Letters k T.B} {t : List S.B → Letters k S.B}
    (a : Input T S c s t)

def f₁ : Total k X Y := total T S c a.src a.tgt a.bij a.graded a.chain

theorem respects (n : ℤ) (x : X) : x ∈ D.w n ↔ a.f₁.e x ∈ E.w n :=
  grade_iff T S c a.bij a.graded n x

theorem basis (i : T.B) : a.f₁.e (T.basis i) = S.decode (c [i]) :=
  underlying_basis T S c a.bij i

variable (N : Normal D E a.f₁)

theorem singleton (i : T.B) :
    adjusted T S c N.toStrict [i] = T.encode N.unary (Finsupp.single i 1) := by
  rw [T.encode_apply,adjusted,linear_back]
  change _ = T.basis.repr (N.e.symm (a.f₁.e (T.basis i)))
  rw [a.basis]

def adjustedIso : Letters k T.B ≃ₗ[k] Letters k T.B :=
  (LinearEquiv.ofBijective (unary c) a.bij).trans (linear T S N.toStrict).symm

theorem adjusted_singleton (i : T.B) :
    adjusted T S c N.toStrict [i] = a.adjustedIso N (Finsupp.single i 1) := by
  change _ = (linear T S N.toStrict).symm (unary c (Finsupp.single i 1))
  rw [unary_single]
  rfl

theorem bijective : Function.Bijective (expand (adjusted T S c N.toStrict)) :=
  expand_bijective _ (a.adjustedIso N) (a.adjusted_singleton N)

#print axioms f₁
#print axioms singleton
#print axioms bijective
end Input
end Taylor
end Unary
end HExt
end HigherReconstruction.Characteristic.K
