import HigherReconstruction.HHBarSmithAdicSlices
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


open Axis Axis.Residual DiagonalEnriched
open HigherReconstruction.BarCoderivation (koszulSign)
open HigherReconstruction.BarTriangular (Letters Words word expand)
open HigherReconstruction.HHBarMap (unary unary_single)
open HigherReconstruction.Characteristic.Unfold (Parity Fiber Bucket)
namespace KoszulModel
variable {d : Bool} {x y : ordinary k I}
set_option maxRecDepth 3500
namespace SmithAdic
open scoped Classical
open SmithPi (reduce reduce_entry)
variable {t u v a : Plain k I} {m n p q : ℕ} {f g : P k I}
/-! The linear differential is exactly the Wg summand of the Smith
matrix. Each exterior basis coefficient is a k-scalar times Xᵢ. -/
open AxisSwap
def L (k I : Type*) [Field k] [Fintype I] [DecidableEq I] : Plain k I :=
  smithD (0:I → P k I)

theorem L_odd : parity (L k I) = -L k I := smithD_odd _

theorem L_sum : L k I = -(∑ i : I, (X i : P k I) • Wg (P k I) i) := by
  rw [L,smithD,decomp_W,decomp_C]
  simp

theorem of_Wg (i : I) : changeRing I (MvPowerSeries.C : k →+* P k I) (Wg k i) =
    Wg (P k I) i := by
  rw [Wg,change_wedge,Wg]
  congr 1
  funext j
  rw [Pi.single_apply,Pi.single_apply]
  split <;> simp

theorem column (i : I) (r s : Leg I) :
    coeffs ((X i : P k I) • Wg (P k I) i) r s =
      monomial (Finsupp.single i 1) (coeffs (Wg k i) r s) := by
  rw [coeffs_smul,← of_Wg,change_coeffs,MvPowerSeries.X,← monomial_zero_eq_C_apply,
    monomial_mul_monomial,add_zero,one_mul]

theorem homogeneous_L : cut 1 (L k I) = L k I := by
  rw [L_sum,map_neg,map_sum]
  apply congrArg Neg.neg
  apply Finset.sum_congr rfl
  intro a _
  apply coeffs_ext
  intro i j
  rw [cut_entry,column]
  apply MvPowerSeries.ext
  intro α
  rw [coeff_homogeneousComponent,coeff_monomial]
  split
  · rfl
  · next h =>
    rw [if_neg (show α ≠ Finsupp.single a 1 from fun e =>
      h (by rw [e,Finsupp.degree_single]))]

#print axioms L_sum
#print axioms column
#print axioms homogeneous_L
end SmithAdic
end KoszulModel
end HExt
end HigherReconstruction.Characteristic.K
