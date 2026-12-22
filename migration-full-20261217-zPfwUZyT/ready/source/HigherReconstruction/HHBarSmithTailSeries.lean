import HigherReconstruction.HHBarSmithLeadBasis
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

/-! Literal one-sided formal series from Smith §3.1, preceding (15).
Define every matrix entry using only finitely many ordered words for
each multiindex. This retains the repeated input multiplicities even
over a non-isolated formal base. -/
open KoszulModel (Plain)
open KoszulModel.SmithPi (End₀ E₀)
open scoped Classical
namespace Tail

def piece (v : (n : ℕ) → (Fin n → I) → k) (n : ℕ) : MvPowerSeries I k :=
  ∑ a : Fin n → I, monomial (Smith.ind a) (v n a)

def series (v : (n : ℕ) → (Fin n → I) → k) : MvPowerSeries I k :=
  fun α => coeff α (piece v α.degree)

theorem radial (v : (n : ℕ) → (Fin n → I) → k) (n : ℕ) :
    homogeneousComponent n (series v) = ∑ a : Fin n → I,
      MvPowerSeries.C (v n a) * ∏ j, MvPowerSeries.X (a j) := by
  have h : homogeneousComponent n (series v) = piece v n := by
    apply MvPowerSeries.ext
    intro α
    rw [coeff_homogeneousComponent]
    split
    · next e => rw [coeff_apply,series,e]
    · next e =>
      rw [piece,map_sum]
      symm
      apply Finset.sum_eq_zero
      intro a _
      exact coeff_monomial_ne (fun h : α = Smith.ind a =>
        e ((congrArg Finsupp.degree h).trans (Smith.ind_degree a))) _
  rw [h,piece]
  exact Finset.sum_congr rfl fun a _ => Smith.monomial_formula a _

theorem at_origin (v : (n : ℕ) → (Fin n → I) → k) :
    constantCoeff (series v) = v 0 Fin.elim0 := by
  rw [← coeff_zero_eq_constantCoeff_apply,coeff_apply,series,Finsupp.degree_zero]
  rw [piece,Fintype.sum_unique,coeff_monomial]
  have z : Smith.ind (default : Fin 0 → I) = 0 := by simp [Smith.ind]
  rw [z,if_pos rfl,Subsingleton.elim (default : Fin 0 → I) Fin.elim0]

def table (v : (n : ℕ) → (Fin n → I) → End₀ k I) :
    Matrix (Leg I) (Leg I) (MvPowerSeries I k) :=
  fun i j => series (fun n a => coeffs (v n a) i j)

def formal (v : (n : ℕ) → (Fin n → I) → End₀ k I) : Plain k I :=
  (LinearMap.toMatrixAlgEquiv (exteriorPiBasis (MvPowerSeries I k) I)).symm (table v)

theorem entry (v : (n : ℕ) → (Fin n → I) → End₀ k I) (i j : Leg I) :
    coeffs (formal v) i j = series (fun n a => coeffs (v n a) i j) := by
  rw [coeffs,← LinearMap.toMatrixAlgEquiv_apply,formal,AlgEquiv.apply_symm_apply]
  rfl

theorem formal_origin (v : (n : ℕ) → (Fin n → I) → End₀ k I) :
    KoszulModel.SmithPi.reduce k I (formal v) = v 0 Fin.elim0 := by
  apply coeffs_ext
  intro i j
  rw [KoszulModel.SmithPi.reduce_entry,entry,at_origin]

end Tail
#print axioms Tail.radial
#print axioms Tail.at_origin
#print axioms Tail.formal_origin
end Monomial
end Unary
end HExt
end HigherReconstruction.Characteristic.K
