import HigherReconstruction.HHBarSmithSourceGenerator
import HigherReconstruction.HHBarSmithAdicWedge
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

/-! Closed first jet of the full right-hand series. Weight one is
computed without an arbitrary linear representative. -/
namespace Tail
open KoszulModel (Plain)
open KoszulModel.SmithPi (End₀)
open KoszulModel.SmithAdic (cut_entry L L_sum of_Wg)
open scoped Classical

theorem matrix_sum {J : Type*} [Fintype J] (f : J → Plain k I) (i j : Leg I) :
    coeffs (∑ a, f a) i j = ∑ a, coeffs (f a) i j := by
  rw [coeffs,LinearMap.sum_apply,map_sum,Finsupp.finset_sum_apply]

theorem matrix_cut_one (v : (n : ℕ) → (Fin n → I) → End₀ k I) :
    KoszulModel.SmithAdic.cut 1 (formal v) = ∑ i : I, (MvPowerSeries.X i : MvPowerSeries I k) •
      changeRing I (MvPowerSeries.C : k →+* MvPowerSeries I k) (v 1 (fun _ => i)) := by
  apply coeffs_ext
  intro i j
  rw [cut_entry,entry,radial,matrix_sum]
  apply Fintype.sum_equiv (Equiv.funUnique (Fin 1) I)
  intro a
  rw [Fintype.prod_unique,coeffs_smul,change_coeffs]
  have e : (fun _ : Fin 1 => Equiv.funUnique (Fin 1) I a) = a := by
    funext x
    exact congrArg a (Subsingleton.elim _ _)
  rw [e,mul_comm]
  rfl

theorem source_linear (T : Palette k I) {μ : List T.S → Letters k T.S}
    (e : T.RightMinimal μ) : KoszulModel.SmithAdic.cut 1 (squifferential T μ) = L k I := by
  rw [squifferential,twist,matrix_cut_one,L_sum,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [first_tensor T e,map_neg,of_Wg,smul_neg]
end Tail
#print axioms Tail.matrix_cut_one
#print axioms Tail.source_linear
end Monomial
end Unary
end HExt
end HigherReconstruction.Characteristic.K
