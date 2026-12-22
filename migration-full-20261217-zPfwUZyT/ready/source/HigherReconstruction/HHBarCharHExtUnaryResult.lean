import HigherReconstruction.HHBarCharHExtUnaryTransfer
import HigherReconstruction.HHBarCharHExtUnaryInput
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
namespace Input
variable [IsScalarTower k X X] [SMulCommClass k X X]
    [IsScalarTower k Y Y] [SMulCommClass k Y Y]
    {T S c} {s : List T.B → Letters k T.B} {t : List S.B → Letters k S.B}
    (a : Input T S c s t) (N : Normal D E a.f₁)

theorem normalized_chain :
    (expand (adjusted T S c N.toStrict)).comp (insertionBar T.g s) =
      (insertionBar T.g (transfer (linear T S N.toStrict) t)).comp
        (expand (adjusted T S c N.toStrict)) := by
  have eq := commutes (linear T S N.toStrict) a.chain
  rw [conjugate_eq _ _ (linear_weight T S N.toStrict)] at eq
  exact eq

theorem normalized_bij : Function.Bijective (unary (adjusted T S c N.toStrict)) := by
  have e : unary (adjusted T S c N.toStrict) = (a.adjustedIso N).toLinearMap := by
    apply Finsupp.lhom_ext
    intro i r
    have hz : r • Finsupp.single i (1:k) = Finsupp.single i r := by
      rw [Finsupp.smul_single',mul_one]
    rw [←hz,map_smul,map_smul,unary_single,a.adjusted_singleton N]
    rfl
  rw [e]
  exact (a.adjustedIso N).bijective

theorem normalized :
    Input T T (adjusted T S c N.toStrict) s (transfer (linear T S N.toStrict) t) :=
  ⟨a.src,transferred T S N.toStrict a.tgt,a.normalized_bij N,
    adjusted_grade T S c N.toStrict a.graded,a.normalized_chain N⟩

/-- All three hypotheses of the normalized bar log, for the actual
adjusted arrays and their conjugated insertion differential. -/
theorem log_input [CharZero k] :
    (∀ i, adjusted T S c N.toStrict [i] = T.encode N.unary (Finsupp.single i 1)) ∧
    (∀ i j, T.encode N.unary (Finsupp.single i 1) j - (Finsupp.single i (1:k)) j ≠ 0 →
       T.e i < T.e j) ∧
    (expand (adjusted T S c N.toStrict)).comp (insertionBar T.g s) =
      (insertionBar T.g (transfer (linear T S N.toStrict) t)).comp
        (expand (adjusted T S c N.toStrict)) :=
  ⟨a.singleton N,N.positive T,a.normalized_chain N⟩

#print axioms normalized
#print axioms log_input
end Input
end Taylor
end Unary
end HExt
end HigherReconstruction.Characteristic.K
