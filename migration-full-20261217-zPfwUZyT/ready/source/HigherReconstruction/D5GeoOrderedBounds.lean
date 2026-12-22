import HigherReconstruction.D5GeoFilteredSplit
import HigherReconstruction.D5GeoOrderedSuffix

/-! # Filtration estimates for ordered substitutions -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry

namespace Moment
open CompletedQuotient
open CompletedGinzburg (finish finish_append composable_append)
open CompletedPathProduct (coeffs sumCuts sumCuts_only_first sumCuts_only_last)

namespace Disk
open GenericDoubleRoot Singular
variable {K : Type*} [Field K]

namespace Ordered

variable {p q : P K} {m n : ℕ}

theorem product (h : p ∈ L K m) (g : q ∈ L K n) : p*q ∈ L K (m+n) :=
  level_mul _ _ _ (Ideal.mul_mem_mul h g)

theorem anywhere (x : P K) : x ∈ L K 0 := by
  change x ∈ F K 0
  simp [F_zero]

theorem anti (h : m ≤ n) : L K n ≤ L K m := level_antitone _ h

theorem τ_small : τ K ∈ L K 1 := by
  rw [← mul_one (τ K),left_τ]
  intro v w
  rw [map_smul,smul_eq_mul]
  exact Ideal.mul_mem_right _ _
    (Ideal.pow_le_pow_right (Nat.sub_le _ _)
      (show (t:Base K) ∈ ideal K ^ 1 by rw [pow_one];exact Ideal.subset_span (Set.mem_singleton _)))

theorem head_zero (h : p ∈ L K 1) : head p = 0 := by
  have e (v : V) : point p v = 0 := by
    rw [point,coef₀,← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact (F_iff _ _).mp h _ _ _ (by decide)
  simp [head,liftPoints,e]

theorem head_fixed (f : V → K) : head (liftPoints f) = liftPoints f := by
  have e (v : V) : point (liftPoints f) v = f v := by
    simp [point,coef₀,coeff_points]
  rw [head,show point _ = f from funext e]

theorem high_iff : p ∈ L K 1 ↔ head p=0 := by
  refine ⟨head_zero,fun h => ?_⟩
  have g : p - head p ∈ L K 1 := remove_head p
  rwa [h,sub_zero] at g

theorem separated (x : P K) (h : ∀ n, x ∈ L K n) : x=0 := by
  apply ext
  intro v w
  rw [map_zero]
  apply PowerSeries.ext
  intro m
  rw [map_zero]
  exact (F_iff _ _).mp (h (m+w.length+1)) v w m (Nat.lt_succ_self _)

theorem eq_of_jets (x y : P K) (h : ∀ n, x-y ∈ L K n) : x=y := sub_eq_zero.mp (separated _ h)

theorem left_split (h : p ∈ L K (n+1)) :
    ∃ (r : P K) (u : Edge → P K), r ∈ L K n ∧ (∀ j, u j ∈ L K n) ∧
      p = τ K*r + ∑ j, arrow j*u j := by
  refine ⟨smaller p,fun j => lstrip j p,smaller_high h,
    fun j => strip_high j h,?_⟩
  have e := decomposition p
  change p = scalarPart p + _ at e
  rwa [scalar_split,head_zero (anti (Nat.le_add_left _ _) h),zero_add] at e

theorem right_split (h : p ∈ L K (n+1)) :
    ∃ (r : P K) (u : Edge → P K), r ∈ L K n ∧ (∀ j, u j ∈ L K n) ∧
      p = τ K*r + ∑ j, u j*arrow j := by
  refine ⟨smaller p,fun j => rstrip j p,smaller_high h,fun j => rstrip_high j h,?_⟩
  have e := order_split p
  rwa [head_zero (anti (Nat.le_add_left _ _) h),zero_add] at e


end Ordered

end Disk

end Moment

end HigherReconstruction.D5Contact.Formal.Geometry
