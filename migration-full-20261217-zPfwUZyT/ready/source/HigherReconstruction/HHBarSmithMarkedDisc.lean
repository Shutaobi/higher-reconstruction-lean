import HigherReconstruction.HHBarSmithSourceGraph
import HigherReconstruction.HHBarSmithPackExchange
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

namespace Tail
open KoszulModel (Plain)
open KoszulModel.SmithPi (End₀ E₀)
open Smith.Pack
open scoped Classical
variable {α β : I →₀ ℕ}
variable (T : Palette k I) (μ : List T.S → Letters k T.S)
/-! The disc potential is a statement about the entire fibre of words
above an exponent, not about an individual word. -/
theorem disc_entry (α : I →₀ ℕ) (a : T.S) :
    (collect α (fun v => taylor μ (Smith.inputs T.axis v))) a =
      coeff α (Smith.disc μ T.axis a) := by
  rw [enumerate,Finsupp.finset_sum_apply,coeff_apply,Smith.disc,Smith.term,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [coeff_monomial]
  split <;> rfl

theorem disc_total {h : P k I} (p : T.Potential μ h) (α : I →₀ ℕ) :
    collect α (fun v => taylor μ (Smith.inputs T.axis v)) =
      coeff α h • Finsupp.single T.u 1 := by
  ext a
  rw [disc_entry,Finsupp.smul_apply,Finsupp.single_apply]
  by_cases e : T.u = a
  · subst a
    rw [p.1,if_pos rfl,smul_eq_mul,mul_one]
  · rw [p.2 a (Ne.symm e),if_neg e,map_zero,smul_zero]

theorem disc_gather {h : P k I} (m0 : μ [] = 0) (p : T.Potential μ h) (α : I →₀ ℕ) :
    collect α (fun v => μ (v.map T.gen)) = coeff α h • Finsupp.single T.u 1 := by
  rw [← disc_total T μ p α]
  congr 1
  funext v
  rw [T.gen_inputs,taylor_word]
  cases v
  · exact m0
  · rfl

end Tail
#print axioms Tail.disc_gather
end Monomial
end Unary
end HExt
end HigherReconstruction.Characteristic.K
