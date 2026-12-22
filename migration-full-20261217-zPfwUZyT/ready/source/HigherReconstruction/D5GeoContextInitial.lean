import HigherReconstruction.D5GeoContext

/-!
# Minimal generators of the jet relation ideal

Each vertex relation has a different nonzero initial two-arrow word.
Thus a relation of order at least three has at least one surrounding
letter modulo any jet of level at least three.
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

namespace Ordered

open Edge
variable {a : Weyl.Vec (Base K)} {N : ℕ}

theorem context_relation (N : ℕ) (x : P K) (hx : x ∈ rel a) :
    ∃ f : V → K, x - points K f * defect a ∈ context a N 1 := by
  have q : defect a ∈ context a N 0 := original (le_closed _ _ (mem_rel a))
  change x ∈ TwoSidedIdeal.span ({defect a} : Set (P K)) at hx
  induction hx using TwoSidedIdeal.span_induction with
  | mem x h =>
    obtain rfl : x = defect a := h
    exact ⟨1,by rw [map_one,one_mul,sub_self];exact Submodule.zero_mem _⟩
  | zero =>
    exact ⟨0,by rw [map_zero,zero_mul,sub_self]; exact Submodule.zero_mem _⟩
  | add x y _ _ h1 h2 =>
    obtain ⟨f,hf⟩ := h1
    obtain ⟨g,hg⟩ := h2
    refine ⟨f+g,?_⟩
    rw [map_add,add_mul,add_sub_add_comm]
    exact (context a N 1).add_mem hf hg
  | neg x _ h =>
    obtain ⟨f,hf⟩ := h
    refine ⟨-f,?_⟩
    rw [map_neg,neg_mul,neg_sub_neg,← neg_sub]
    exact (context a N 1).neg_mem hf
  | left_absorb y x _ h =>
    obtain ⟨f,hf⟩ := h
    refine ⟨point y*f,?_⟩
    have hy : y - points K (point y) ∈ level (ideal K) 1 := remove_head _
    have t : (y - points K (point y)) * (points K f * defect a) ∈ context a N 1 :=
      attach_left hy ((context a N 0).mul_mem_left _ q)
    have e : y*(x - points K f*defect a) ∈ context a N 1 := (context a N 1).mul_mem_left _ hf
    rw [map_mul,mul_assoc]
    rw [sub_mul] at t
    rw [mul_sub] at e
    simpa only [sub_add_sub_cancel] using (context a N 1).add_mem e t
  | right_absorb y x _ h =>
    obtain ⟨f,hf⟩ := h
    refine ⟨f*point y,?_⟩
    have hy : y - points K (point y) ∈ level (ideal K) 1 := remove_head _
    have t : points K f * defect a * (y - points K (point y)) ∈ context a N 1 :=
      attach_right ((context a N 0).mul_mem_left _ q) hy
    have e : (x - points K f*defect a)*y ∈ context a N 1 := (context a N 1).mul_mem_right _ hf
    rw [map_mul,mul_assoc,(point_defect _ _).eq,← mul_assoc]
    rw [mul_sub] at t
    rw [sub_mul] at e
    simpa only [sub_add_sub_cancel] using (context a N 1).add_mem e t


theorem first_layer {p : P K} (h : p ∈ context a N 0) :
    ∃ f : V → K, p - points K f * defect a ∈ context a N 1 := by
  rw [context] at h
  obtain ⟨r,hr,z,hz,rfl⟩ := Submodule.mem_sup.mp h
  obtain ⟨f,hf⟩ := context_relation N r hr
  exact ⟨f,by rw [add_sub_right_comm];exact (context a N 1).add_mem hf (contained hz)⟩

theorem all_vertices (v : V) : ∃ j : Edge, src j = v := by
  fin_cases v
  · exact ⟨u₁,rfl⟩
  · exact ⟨u₂,rfl⟩
  · exact ⟨Edge.plus,rfl⟩
  · exact ⟨qplus,rfl⟩
  · exact ⟨qminus,rfl⟩

theorem detect {f : V → K} (h : points K f * defect a ∈ L K 3) : f=0 := by
  change liftPoints f * defect a ∈ F K 3 at h
  funext v
  obtain ⟨j,rfl⟩ := all_vertices v
  have e := (F_iff _ _).mp h (src j) [j,rev j] 0 (by simp)
  rw [left_points,defect,map_sub,no_arrow,sub_zero,PowerSeries.coeff_zero_eq_constantCoeff_apply,
    map_mul,PowerSeries.constantCoeff_C] at e
  change f (src j) * coef₀ (src j) [j,rev j] μ = 0 at e
  rw [← weighted_one,read_edge] at e
  cases t : orientation j <;> simpa [t] using e

theorem high_context (low : ∀ i, a i ∈ ideal K ^ 2) (hN : 3 ≤ N)
    {p : P K} (h : p ∈ context a N 0) (hp : p ∈ L K 3) : p ∈ context a N 1 := by
  obtain ⟨f,hf⟩ := first_layer h
  have c : points K f * defect a ∈ L K 3 := by
    simpa only [sub_sub_cancel] using
      (L K 3).sub_mem hp (context_high (n:=1) low hN hf)
  rwa [detect c,map_zero,zero_mul,sub_zero] at hf


end Ordered

end Disk

end Moment

end HigherReconstruction.D5Contact.Formal.Geometry
