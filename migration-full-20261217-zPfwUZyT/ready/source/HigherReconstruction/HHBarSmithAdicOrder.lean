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
/-! Formal order on finite matrices and the exact one-step
improvement criterion. -/
def High (n : ℕ) (t : Plain k I) := ∀ i < n, cut i t = 0

namespace High
theorem mono (h : High n t) (e : m ≤ n) : High m t := fun i p => h i (p.trans_le e)

theorem low (t : Plain k I) : High 0 t := fun _ h => (Nat.not_lt_zero _ h).elim

theorem zero (n : ℕ) : High n (0:Plain k I) := fun i _ => map_zero (cut i)

theorem add (h : High n t) (g : High n u) : High n (t+u) := by
  intro i l
  rw [map_add,h i l,g i l,add_zero]

theorem sub (h : High n t) (g : High n u) : High n (t-u) := by
  intro i l
  rw [map_sub,h i l,g i l,sub_zero]

theorem step (h : High n t) (e : cut n t = 0) : High (n+1) t := by
  intro i l
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with rfl | q
  · exact e
  · exact h i q

theorem of_coeff (h : ∀ i j : Leg I, ∀ α : I →₀ ℕ, α.degree < n → coeff α (coeffs t i j) = 0) :
    High n t := by
  intro p hp
  apply coeffs_ext
  intro i j
  apply MvPowerSeries.ext
  intro α
  rw [cut_entry,coeff_homogeneousComponent,zero_entry,map_zero]
  split
  · next e => exact h i j α (by omega)
  · rfl

theorem at_coeff (h : High n t) (i j : Leg I) (α : I →₀ ℕ) (e : α.degree < n) :
    coeff α (coeffs t i j) = 0 := by
  have q := coeff_homogeneousComponent α.degree α (coeffs t i j)
  rw [if_pos rfl,← cut_entry,h α.degree e,zero_entry,map_zero] at q
  exact q.symm

theorem at_order (h : High n t) (i j : Leg I) : n ≤ (coeffs t i j).order :=
  MvPowerSeries.nat_le_order (h.at_coeff i j)

theorem of_cut (p : ℕ) (t : Plain k I) : High p (cut p t) := by
  apply of_coeff
  intro i j α e
  rw [cut_entry,coeff_homogeneousComponent,if_neg e.ne]

theorem origin (h : High 1 t) : reduce k I t = 0 := by
  apply coeffs_ext
  intro i j
  rw [reduce_entry,← coeff_zero_eq_constantCoeff_apply,h.at_coeff _ _ _ (by simp)]
  simp [coeffs]

theorem of_origin (h : reduce k I t = 0) : High 1 t := by
  apply of_coeff
  intro i j α e
  rw [(Finsupp.degree_eq_zero_iff α).mp (by omega),coeff_zero_eq_constantCoeff_apply,
    ← reduce_entry,h]
  simp [coeffs]

theorem product (h : High n t) (g : High m u) :
    cut (n+m) (t*u) = cut n t * cut m u := by
  apply coeffs_ext
  intro i j
  rw [cut_entry,coeffs_mul,map_sum,coeffs_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [cut_entry,cut_entry]
  exact homogeneousComponent_mul_of_le_order (h.at_order _ _) (g.at_order _ _)

theorem mul (h : High n t) (g : High m u) : High (n+m) (t*u) := by
  apply of_coeff
  intro i j α e
  rw [coeffs_mul,map_sum]
  apply Finset.sum_eq_zero
  intro a _
  apply MvPowerSeries.coeff_of_lt_order
  refine lt_of_lt_of_le ?_ MvPowerSeries.le_order_mul
  refine lt_of_lt_of_le ?_ (add_le_add (h.at_order i a) (g.at_order a j))
  rw [← Nat.cast_add]
  exact Nat.cast_lt.mpr e
end High

#print axioms High.step
#print axioms High.of_origin
#print axioms High.product
#print axioms High.mul
end SmithAdic
end KoszulModel
end HExt
end HigherReconstruction.Characteristic.K
