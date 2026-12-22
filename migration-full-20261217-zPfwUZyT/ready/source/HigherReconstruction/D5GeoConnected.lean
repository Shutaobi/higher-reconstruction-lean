import HigherReconstruction.D5GeoTwoSteps

/-!
# Leading moment relations: both endpoints and connectedness

The opposite length-two words compare the two endpoint coefficients.
A vertex-scalar comparison then kills the common discrepancy whenever
the leading parameter is not in the kernel of the moment matrix.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry

namespace Moment
open CompletedQuotient
open CompletedGinzburg (finish finish_append composable_append)
open CompletedPathProduct (coeffs sumCuts sumCuts_only_first sumCuts_only_last)

namespace Disk
open GenericDoubleRoot Singular
variable {K : Type*} [Field K]

open Edge

variable {s : Edge → K} {a : Weyl.Vec (Base K)} {f : V → K}

theorem check_edge (h : weighted s - μ - liftPoints f * defect a ∈ F K 3) (j : Edge) :
    (if orientation j then s j - 1 else - (s (rev j) - 1)) =
      f (src j) * (if orientation j then 1 else -1) := by
  have e := (F_iff _ _).mp h (src j) [j,rev j] 0 (by simp)
  simp only [PowerSeries.coeff_zero_eq_constantCoeff_apply,map_sub,left_points,defect,no_arrow,
    sub_zero,map_mul,PowerSeries.constantCoeff_C] at e
  rw [sub_eq_zero] at e
  have g := read_edge (K:=K) 1 j
  rw [weighted_one] at g
  change coef₀ _ _ (weighted s) - coef₀ _ _ μ = f (src j)*coef₀ _ _ μ at e
  rw [read_edge,g] at e
  cases d : orientation j <;> simpa [d,sub_eq_add_neg,add_comm] using e

theorem constant_vertices (h : weighted s - μ - liftPoints f * defect a ∈ F K 3)
    (v : V) : f v = f 0 := by
  have eq (j : Edge) (p : orientation j = true) : f (src j) = f (src (rev j)) := by
    have he := check_edge h j
    have hr := check_edge h (rev j)
    have m : orientation (rev j) = false := by cases j <;> simp_all [orientation,rev]
    simp [p] at he
    rw [if_neg (by simp [m]),rev_rev,he,if_neg (by simp [m]),mul_neg,mul_one] at hr
    exact neg_injective hr
  have h₁ : f 0 = f 1 := eq u₁ rfl
  have h₂ : f 1 = f 2 := eq u₂ rfl
  have h₃ : f 2 = f 3 := eq Edge.plus rfl
  have h₄ : f 2 = f 4 := eq Edge.minus rfl
  fin_cases v <;> simp [← h₁,← h₂,← h₃,← h₄]

theorem read_leading {β : Weyl.Vec K} (lead : HasLeading a β) (v : V) :
    PowerSeries.coeff 2 (Weyl.momentE a v) = Weyl.momentE β v := by
  have g (j : V) : PowerSeries.coeff 2 (a j) = β j := by
    have r := (coeff_test _ _).mp (lead j) 2 (by decide)
    simpa [t,PowerSeries.coeff_C_mul_X_pow,sub_eq_zero] using r
  fin_cases v <;> simp [Weyl.momentE,g]

theorem check_vertex (h : weighted s - μ - liftPoints f * defect a ∈ F K 3)
    {β : Weyl.Vec K} (lead : HasLeading a β) (v : V) :
    f v * Weyl.momentE β v = 0 := by
  have e := (F_iff _ _).mp h v [] 2 (by decide)
  simp only [defect,← weighted_one,map_sub,left_points,no_scalar,
    read_vertex,PowerSeries.coeff_C_mul,read_leading lead,sub_zero,
    zero_sub,mul_neg,neg_neg] at e
  exact e

theorem normalized_edges (low : ∀ i, a i ∈ ideal K ^ 2)
    {β : Weyl.Vec K} (lead : HasLeading a β) (nd : Weyl.momentE β ≠ 0)
    (h : π (ideal K) a (weighted s - μ) ∈ cut (ideal K) a 3) :
    ∀ j, orientation j = true → s j = 1 := by
  obtain ⟨f,hf⟩ := relation_mod3 low _ h
  have e (v : V) : f v = f 0 := constant_vertices hf v
  have z : f 0 = 0 := by
    by_contra ne
    apply nd
    funext v
    have hv := check_vertex hf lead v
    rw [e] at hv
    exact (mul_eq_zero.mp hv).resolve_left ne
  intro j hj
  have r := check_edge hf j
  simpa [hj,e (src j),z,sub_eq_zero] using r


end Disk

end Moment

end HigherReconstruction.D5Contact.Formal.Geometry
