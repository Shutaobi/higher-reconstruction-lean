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
/-! A homogeneous left factor shifts the requested formal degree.
No lower-bound hypothesis on the unknown primitive is used here. -/
theorem factor_cut (h : homogeneousComponent p f = f) (q : ℕ) (g : P k I) :
    homogeneousComponent (p+q) (f*g) = f*homogeneousComponent q g := by
  have van {d : I →₀ ℕ} (e : d.degree ≠ p) : coeff d f = 0 := by
    rw [← h,coeff_homogeneousComponent,if_neg e]
  apply MvPowerSeries.ext
  intro α
  rw [coeff_homogeneousComponent,coeff_mul,coeff_mul]
  by_cases hp : α.degree = p+q
  · rw [if_pos hp]
    apply Finset.sum_congr rfl
    intro i hi
    have d := Finset.mem_antidiagonal.mp hi
    have z : i.1.degree+i.2.degree = α.degree := by rw [← Finsupp.degree_add,d]
    rw [coeff_homogeneousComponent]
    by_cases e : i.1.degree = p
    · rw [if_pos (show i.2.degree = q by omega)]
    · rw [van e,zero_mul,zero_mul]
  · rw [if_neg hp]
    symm
    apply Finset.sum_eq_zero
    intro i hi
    have d := Finset.mem_antidiagonal.mp hi
    have z : i.1.degree+i.2.degree = α.degree := by rw [← Finsupp.degree_add,d]
    rw [coeff_homogeneousComponent]
    by_cases e : i.1.degree = p
    · rw [if_neg (show i.2.degree ≠ q by omega),mul_zero]
    · rw [van e,zero_mul]

theorem degree_entry (h : cut p t = t) (i j : Leg I) :
    homogeneousComponent p (coeffs t i j) = coeffs t i j := by
  rw [← cut_entry,h]

theorem cut_mul_left (h : cut p t = t) (q : ℕ) (u : Plain k I) :
    cut (p+q) (t*u) = t*cut q u := by
  apply coeffs_ext
  intro i j
  rw [cut_entry,coeffs_mul,map_sum,coeffs_mul]
  apply Finset.sum_congr rfl
  intro a _
  rw [cut_entry,factor_cut (degree_entry h _ _)]

theorem cut_mul_right (h : cut p t = t) (q : ℕ) (u : Plain k I) :
    cut (p+q) (u*t) = cut q u*t := by
  apply coeffs_ext
  intro i j
  rw [cut_entry,coeffs_mul,map_sum,coeffs_mul]
  apply Finset.sum_congr rfl
  intro a _
  rw [cut_entry,mul_comm (coeffs u _ _),factor_cut (degree_entry h _ _),mul_comm]

theorem cut_delta (h : cut p t = t) (q : ℕ) (u : Plain k I) :
    cut (p+q) (delta t u) = delta t (cut q u) := by
  rw [CompletedDiagonalOperators.delta_apply,map_sub,cut_mul_left h,cut_mul_right h,cut_parity]
  rfl

#print axioms factor_cut
#print axioms cut_delta
end SmithAdic
end KoszulModel
end HExt
end HigherReconstruction.Characteristic.K
