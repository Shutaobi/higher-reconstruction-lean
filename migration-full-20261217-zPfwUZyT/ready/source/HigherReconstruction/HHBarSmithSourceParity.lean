import HigherReconstruction.HHBarSmithSourceTerms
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

/-! Parity commutes with taking the infinite family of formal
coefficients. The argument tests every multiindex separately. -/
namespace Tail
open KoszulModel.SmithPi (End₀)
local notation "eps" => DiagonalWeights.twist

theorem neg_series (v : (n : ℕ) → (Fin n → I) → k) :
    series (fun n a => -v n a) = -series v := by
  have h (p : ℕ) : piece (fun n a => -v n a) p = -piece v p := by
    rw [piece,piece,← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun a _ => map_neg _ _
  apply MvPowerSeries.ext
  intro α
  rw [map_neg,coeff_apply,coeff_apply,series,series,h,map_neg]

theorem eps_series (p : ℤ) (v : (n : ℕ) → (Fin n → I) → k) :
    eps p (series v) = series (fun n a => eps p (v n a)) := by
  by_cases e : p%2 = 0
  · simp only [DiagonalWeights.twist,e,if_true]
  · simp only [DiagonalWeights.twist,if_neg e,neg_series]

theorem eps_entry {R : Type*} [CommRing R] (p : ℤ) (x : DiagonalOrdinary.E R I)
    (i j : Leg I) : coeffs (eps p x) i j = eps p (coeffs x i j) := by
  unfold DiagonalWeights.twist
  split
  · rfl
  · simp only [coeffs,LinearMap.neg_apply,map_neg,Finsupp.neg_apply]

theorem formal_parity (p : ℤ) (v : (n : ℕ) → (Fin n → I) → End₀ k I)
    (h : ∀ n a, CompletedDiagonalOperators.parity (v n a) = koszulSign k p • v n a) :
    CompletedDiagonalOperators.parity (formal v) = eps p (formal v) := by
  apply coeffs_ext
  intro i j
  rw [coeffs_parity,entry,eps_entry,entry,eps_series,eps_series,eps_series]
  apply congrArg series
  funext n a
  rw [← coeffs_parity,h]
  exact (congrArg (fun x : End₀ k I => coeffs x i j)
    (KoszulModel.twist_sign (k:=k) p (v n a)).symm).trans (eps_entry p _ _ _)

variable (T : Palette k I) {μ : List T.S → Letters k T.S}
theorem twist_grade (g : Unfold.Parity T.g T.g 1 μ) (w : List T.S) :
    CompletedDiagonalOperators.parity (twist T μ w) =
      koszulSign k (degree T.g w+1) • twist T μ w := by
  exact (formal_parity _ _ (termwise T g w)).trans
    (KoszulModel.twist_sign (k:=k) _ (twist T μ w))

theorem phi_grade (g : Unfold.Parity T.g T.g 1 μ) (w : List T.S) :
    CompletedDiagonalOperators.parity (phi T μ w) =
      koszulSign k (degree T.g w+1) • phi T μ w := by
  unfold phi
  split
  · rw [map_zero,smul_zero]
  · exact twist_grade T g w

theorem twist_odd (g : Unfold.Parity T.g T.g 1 μ) :
    CompletedDiagonalOperators.parity (squifferential T μ) = -squifferential T μ := by
  rw [squifferential,twist_grade T g,show degree T.g []+1 = 1 by rfl,sign_one]
  exact neg_one_smul k (twist T μ [])

end Tail

#print axioms Tail.formal_parity
#print axioms Tail.phi_grade
#print axioms Tail.twist_odd
end Monomial
end Unary
end HExt
end HigherReconstruction.Characteristic.K
