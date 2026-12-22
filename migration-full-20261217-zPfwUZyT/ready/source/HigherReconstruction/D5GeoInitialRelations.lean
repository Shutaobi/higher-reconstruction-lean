import HigherReconstruction.D5GeoDiagonalHead

/-!
# Initial ideal in auxiliary degree four

In degree four all two-sided combinations of moment relations have
vertex-scalar coefficients. This is proved directly for the closed
relation ideal, with the error measured in the joint filtration.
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

variable {a : Weyl.Vec (Base K)}

theorem leading_relation (low : ∀ i, a i ∈ ideal K ^ 2) (x : P K) (hx : x ∈ rel a) :
    ∃ f : V → K, x - points K f * defect a ∈ F K 3 := by
  have q := defect_high a low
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
    exact (F K 3).add_mem hf hg
  | neg x _ h =>
    obtain ⟨f,hf⟩ := h
    refine ⟨-f,?_⟩
    rw [map_neg,neg_mul,neg_sub_neg,← neg_sub]
    exact (F K 3).neg_mem hf
  | left_absorb y x _ h =>
    obtain ⟨f,hf⟩ := h
    refine ⟨point y*f,?_⟩
    have hy : y - points K (point y) ∈ level (ideal K) 1 := remove_head _
    have t : (y - points K (point y)) * (points K f * defect a) ∈ F K 3 :=
      level_mul _ 1 2 (Ideal.mul_mem_mul hy ((level _ 2).mul_mem_left _ q))
    have e : y*(x - points K f*defect a) ∈ F K 3 := (level _ 3).mul_mem_left _ hf
    rw [map_mul,mul_assoc]
    rw [sub_mul] at t
    rw [mul_sub] at e
    simpa only [sub_add_sub_cancel] using (F K 3).add_mem e t
  | right_absorb y x _ h =>
    obtain ⟨f,hf⟩ := h
    refine ⟨f*point y,?_⟩
    have hy : y - points K (point y) ∈ level (ideal K) 1 := remove_head _
    have t : points K f * defect a * (y - points K (point y)) ∈ F K 3 :=
      level_mul _ 2 1 (Ideal.mul_mem_mul ((level _ 2).mul_mem_left _ q) hy)
    have e : (x - points K f*defect a)*y ∈ F K 3 := (level _ 3).mul_mem_right _ hf
    rw [map_mul,mul_assoc,(point_defect _ _).eq,← mul_assoc]
    rw [mul_sub] at t
    rw [sub_mul] at e
    simpa only [sub_add_sub_cancel] using (F K 3).add_mem e t

theorem relation_mod3 (low : ∀ i, a i ∈ ideal K ^ 2) (x : P K)
    (hx : π (ideal K) a x ∈ cut (ideal K) a 3) :
    ∃ f : V → K, x - points K f * defect a ∈ F K 3 := by
  obtain ⟨y,hy,he⟩ := (mem_cut _ _ _ _).mp hx
  have t : x-y ∈ closed (ideal K) a := (vanish _ _ _).mp (by rw [map_sub,he,sub_self])
  obtain ⟨z,hz,hh⟩ := (mem_closed _ _ _).mp t 3
  obtain ⟨f,hf⟩ := leading_relation low z hz
  refine ⟨f,?_⟩
  have hxy : x-z ∈ F K 3 := by
    rw [sub_right_comm] at hh
    simpa only [sub_add_cancel] using (F K 3).add_mem hh hy
  simpa only [sub_add_sub_cancel] using (F K 3).add_mem hxy hf


end Disk

end Moment

end HigherReconstruction.D5Contact.Formal.Geometry
