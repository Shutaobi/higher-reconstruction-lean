import HigherReconstruction.HHBarSmithSourceSigns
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

/-! Termwise parity intertwining for (16), including the arity-zero
case used to show that d_E is odd. -/
namespace Tail
open KoszulModel.SmithPi (End₀)
variable (T : Palette k I) {μ : List T.S → Letters k T.S}

theorem value (μ : List T.S → Letters k T.S) (w : List T.S)
    (n : ℕ) (i : Fin n → I) (a : T.S) :
    tensor T μ w n i (Palette.down k I a.val) =
      koszulSign k (T.g a + 1) • T.encode (μ (w ++ [a] ++ (List.ofFn i).map T.gen)) := by
  rw [tensor,operator_on,T.gen_inputs,← BarTriangular.word_append,map_smul,taylor_word]
  cases w <;> rfl

theorem sign_value (g : Unfold.Parity T.g T.g 1 μ) (w : List T.S)
    (n : ℕ) (i : Fin n → I) (a : T.S) :
    CompletedDiagonalOperators.parity (tensor T μ w n i) (Palette.down k I a.val) =
      koszulSign k (degree T.g w+1) • tensor T μ w n i (Palette.down k I a.val) := by
  change KoszulWick.sign (tensor T μ w n i (KoszulWick.sign (Palette.down k I a.val))) = _
  rw [input_sign,map_smul,value,sign_smul_involutive,output_sign T g,
    degree_append,degree_append,degree_gen T,add_zero,smul_smul,← koszulSign_add]
  have h : degree T.g [a] = T.g a := by simp [BarTriangular.degree]
  rw [h,show degree T.g w + T.g a + 2 = degree T.g w + 1 + (T.g a+1) by omega]

theorem termwise (g : Unfold.Parity T.g T.g 1 μ) (w : List T.S)
    (n : ℕ) (i : Fin n → I) :
    CompletedDiagonalOperators.parity (tensor T μ w n i) =
      koszulSign k (degree T.g w+1) • tensor T μ w n i := by
  have e : (CompletedDiagonalOperators.parity (tensor T μ w n i)).comp T.encode =
      (koszulSign k (degree T.g w+1) • tensor T μ w n i : End₀ k I).comp T.encode := by
    apply Finsupp.lhom_ext
    intro j r
    rw [LinearMap.comp_apply,LinearMap.comp_apply,T.encode_single,map_smul,map_smul,
      sign_value T g]
    rfl
  apply LinearMap.ext
  intro x
  obtain ⟨y,rfl⟩ := T.evaluation.surjective x
  exact LinearMap.congr_fun e y

end Tail
#print axioms Tail.value
#print axioms Tail.termwise
end Monomial
end Unary
end HExt
end HigherReconstruction.Characteristic.K
