import HigherReconstruction.GFPerm
import HigherReconstruction.GFRadical

/-!
# One inner unit simultaneously rectifies the entire marked frame
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Relabel
open Edge
universe u
variable {K B : Type u} [Field K] [Ring B] [Algebra K B]
set_option maxHeartbeats 1800000
open Vanish Length
variable {D : Diagram (0 : Weyl.Vec K) B} (p : Presented D)



variable (D) (α : B ≃ₐ[K] B) (σ : Equiv.Perm V)

def align : B := ∑ i : V, α (D.E i) * D.E (σ i)

theorem align_left (i : V) :
    α (D.E i) * align D α σ = α (D.E i) * D.E (σ i) := by
  rw [align,Finset.mul_sum,Finset.sum_eq_single i]
  · rw [←mul_assoc,←map_mul,D.idem]
  · intro j _ h
    rw [←mul_assoc,←map_mul,D.ortho,if_neg (Ne.symm h),map_zero,zero_mul]
  · simp

theorem align_right (i : V) :
    align D α σ * D.E (σ i) = α (D.E i) * D.E (σ i) := by
  rw [align,Finset.sum_mul,Finset.sum_eq_single i]
  · rw [mul_assoc,D.idem]
  · intro j _ h
    rw [mul_assoc,D.ortho,if_neg (σ.injective.ne h),mul_zero]
  · simp

variable {D}

theorem invertible
    (h : ∀ i j, χ p j (α (D.E i)) = if j = σ i then 1 else 0) :
    IsUnit (align D α σ) := by
  apply unit p
  intro j
  obtain ⟨i,rfl⟩ := σ.surjective j
  rw [align,map_sum,Finset.sum_eq_single i]
  · rw [map_mul,h,χ_e,if_pos rfl,one_mul]
  · intro l _ hl
    rw [map_mul,h,if_neg (σ.injective.ne (Ne.symm hl)),zero_mul]
  · simp

include p in
theorem simultaneous :
    ∃ u : Bˣ, ∃ σ : Equiv.Perm V, ∀ i, α (D.E i) = ↑u * D.E (σ i) * ↑u⁻¹ := by
  obtain ⟨π,hπ⟩ := permutes p α
  obtain ⟨u,h⟩ := invertible p α π hπ
  refine ⟨u,π,fun i => ?_⟩
  have e : α (D.E i) * ↑u = ↑u * D.E (π i) := by
    rw [h,align_left,align_right]
  rw [←e,mul_assoc,Units.mul_inv, mul_one]

#print axioms simultaneous
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Relabel

