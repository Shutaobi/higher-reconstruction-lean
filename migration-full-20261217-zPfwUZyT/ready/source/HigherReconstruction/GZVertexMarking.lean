import Mathlib.RingTheory.Jacobson.Ideal

/-! Simultaneous strict marking of lifted quotient vertices in a ring.
The chosen lifts need only agree modulo the actual Jacobson radical. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Marking

open Finset
variable {A : Type*} [Ring A] {I : Type*} [Fintype I]

def align (e f : I → A) : A := ∑ i, f i * e i

theorem differ (e f : I → A) (completeE : ∑ i, e i = 1)
    (idemE : ∀ i, e i * e i = e i) :
    align e f - 1 = ∑ i, (f i - e i) * e i := by
  conv_lhs => rw [← completeE]
  rw [align,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [sub_mul,idemE]

theorem intertwine (e f : I → A) (idemE : ∀ i, e i * e i = e i)
    (idemF : ∀ i, f i * f i = f i)
    (orthoE : ∀ i j, i ≠ j → e i * e j = 0)
    (orthoF : ∀ i j, i ≠ j → f i * f j = 0) (i : I) :
    f i * align e f = align e f * e i := by
  classical
  rw [align,mul_sum,sum_mul]
  have left : (∑ j, f i * (f j * e j)) = f i * e i := by
    rw [sum_eq_single i]
    · rw [← mul_assoc,idemF]
    · intro j _ h
      rw [← mul_assoc,orthoF i j h.symm,zero_mul]
    · simp
  have right : (∑ j, f j * e j * e i) = f i * e i := by
    rw [sum_eq_single i]
    · rw [mul_assoc,idemE]
    · intro j _ h
      rw [mul_assoc,orthoE j i h,mul_zero]
    · simp
  rw [left,right]

theorem jacobson_left_inverse (s : A)
    (h : s - 1 ∈ TwoSidedIdeal.jacobson (⊥ : TwoSidedIdeal A)) : ∃ z : A, z * s = 1 := by
  obtain ⟨z,hz⟩ := (TwoSidedIdeal.mem_jacobson_iff.mp h) 1
  have e : z * 1 * (s - 1) + z - 1 = 0 := by simpa only [TwoSidedIdeal.mem_bot] using hz
  simp only [mul_one,mul_sub,sub_add_cancel] at e
  exact ⟨z,sub_eq_zero.mp e⟩

theorem jacobson_unit (s : A)
    (h : s - 1 ∈ TwoSidedIdeal.jacobson (⊥ : TwoSidedIdeal A)) : IsUnit s := by
  obtain ⟨z,hz⟩ := jacobson_left_inverse s h
  have e : z-1 = -(z*(s-1)) := by rw [mul_sub,hz,mul_one,neg_sub]
  have hzJ : z-1 ∈ TwoSidedIdeal.jacobson (⊥ : TwoSidedIdeal A) := by
    rw [e]
    exact TwoSidedIdeal.neg_mem _ (TwoSidedIdeal.mul_mem_left _ _ _ h)
  obtain ⟨w,hw⟩ := jacobson_left_inverse z hzJ
  have he : s = w := by rw [← one_mul s,← hw,mul_assoc,hz,mul_one]
  exact ⟨⟨s,z,he.symm ▸ hw,hz⟩,rfl⟩

theorem align_unit (e f : I → A) (completeE : ∑ i, e i = 1)
    (idemE : ∀ i, e i * e i = e i)
    (near : ∀ i, f i - e i ∈ TwoSidedIdeal.jacobson (⊥ : TwoSidedIdeal A)) : IsUnit (align e f) := by
  apply jacobson_unit
  rw [differ e f completeE idemE]
  have hSum : (∑ i, (f i - e i) * e i) ∈ TwoSidedIdeal.jacobson (⊥ : TwoSidedIdeal A) := by
    exact sum_mem fun i _ => TwoSidedIdeal.mul_mem_right _ _ _ (near i)
  exact hSum

theorem simultaneous_conjugation (e f : I → A) (completeE : ∑ i, e i = 1)
    (idemE : ∀ i, e i * e i = e i) (idemF : ∀ i, f i * f i = f i)
    (orthoE : ∀ i j, i ≠ j → e i * e j = 0) (orthoF : ∀ i j, i ≠ j → f i * f j = 0)
    (near : ∀ i, f i - e i ∈ TwoSidedIdeal.jacobson (⊥ : TwoSidedIdeal A)) :
    ∃ s : Aˣ, (s:A) = align e f ∧ ∀ i, (s:A) * e i * (↑s⁻¹:A) = f i := by
  obtain ⟨s,hs⟩ := align_unit e f completeE idemE near
  refine ⟨s,hs,fun i => ?_⟩
  have H : f i * (s:A) = (s:A) * e i := by rw [hs]; exact intertwine e f idemE idemF orthoE orthoF i
  rw [← H,mul_assoc,s.mul_inv,mul_one]

#print axioms align_unit
#print axioms jacobson_unit
#print axioms simultaneous_conjugation
end HigherReconstruction.PCDual.GZ.Marking
