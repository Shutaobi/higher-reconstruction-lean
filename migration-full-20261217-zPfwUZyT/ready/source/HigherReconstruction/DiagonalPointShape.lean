import HigherReconstruction.DiagonalPointSlice
import HigherReconstruction.DiagonalNonlinearPotential

/-!
# Checking the required linear terms for split-coordinate choices of b
In the cubic directions bᵢ has order at least two; the single square,
when present, is a nonzero constant times its coordinate.
-/
noncomputable section
namespace HigherReconstruction.PointRecovery.Corner
open CompletedDiagonalOperators DiagonalWeights DiagonalMixed DiagonalExterior
open ExteriorFiniteBasis FormalDiagonalHessian KoszulExteriorCone
universe u v
variable {A : Type u} [CommRing A] {I : Type v} [DecidableEq I]
set_option maxHeartbeats 460000
set_option synthInstance.maxHeartbeats 100000
open MvPowerSeries FormalSeriesPartial CompletedDiagonalSpecialization DiagonalOrdinary
open Characteristic.K.Axis.MatrixBar
variable {k : Type u} [Field k] [Fintype I] {b : I → P k I} {s : Option I} {U : Set I}
open Characteristic.K.Axis.Hyper
universe w
variable {J : Type w} {T : Finset I} {y w : J → I} {x : ordinary k I}

structure Normal (s : Option I) (y w : J → I) (b : I → P k I) : Prop where
  square : ∀ j, some j = s → j ∉ Set.range w ∧
    ∃ a : k, a ≠ 0 ∧ b j = a • (MvPowerSeries.X j : P k I)
  high : ∀ j, j ∉ Set.range y → j ∉ Set.range w → some j ≠ s →
    b j ∈ IsLocalRing.maximalIdeal (P k I) ^ 2

variable (B : Blocks T b y w) (N : Normal s y w b)

omit [Fintype I] in
include B N in
theorem ordinary_shape (h : ∀ j, constantCoeff (b j) = 0) :
    Shape s (Set.range w) b := by
  have off (j : I) (hj : j ∉ Set.range w) (i : I) (hi : i ≠ j) :
      coeff (bump j) (b i) = 0 := by
    by_cases e : i ∈ Set.range y
    · obtain ⟨l,rfl⟩ := e
      rw [B.col,bump,coeff_index_single_X,if_neg (show j ≠ w l by
        rintro rfl; exact hj ⟨l,rfl⟩)]
    by_cases r : i ∈ Set.range w
    · obtain ⟨l,rfl⟩ := r
      rw [B.zero,map_zero]
    by_cases t : some i = s
    · obtain ⟨a,_,u⟩ := (N.square i t).2
      rw [u,map_smul,bump,coeff_index_single_X,if_neg (Ne.symm hi),smul_zero]
    exact vanishes_linear (N.high i e r t) j
  refine ⟨h,?_,?_⟩
  · intro j hj e i
    by_cases hij : i = j
    · subst i
      by_cases u : j ∈ Set.range y
      · obtain ⟨l,rfl⟩ := u
        rw [B.col,bump,coeff_index_single_X,if_neg (B.apart _ _)]
      exact vanishes_linear (N.high j u hj e) j
    exact off j hj i hij
  · intro j e
    obtain ⟨r,a,ha,hb⟩ := N.square j e
    refine ⟨?_,off j r⟩
    rw [hb,map_smul,bump,coeff_index_single_self_X,smul_eq_mul,mul_one]
    exact ha

#print axioms ordinary_shape
end HigherReconstruction.PointRecovery.Corner
end
