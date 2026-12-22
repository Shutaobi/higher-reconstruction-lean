import HigherReconstruction.D5GeoCocentre

/-!
# Multiplicative order estimates in A_b

The cut of index n is defined by the actual image of level n of the
completed path algebra. In particular a witness for membership is a
lifted series, not just a homogeneous expression in a free algebra.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry

namespace Moment
open CompletedQuotient
open CompletedGinzburg (finish finish_append composable_append)
open CompletedPathProduct (coeffs sumCuts sumCuts_only_first sumCuts_only_last)

variable {R : Type*} [CommRing R] {I : Ideal R} {b : Weyl.Vec R}
  {x y : A I b} {m n : ℕ}

theorem in_cut_mul (hx : x ∈ cut I b m) (hy : y ∈ cut I b n) : x*y ∈ cut I b (m+n) := by
  obtain ⟨u,hu,rfl⟩ := (mem_cut _ _ _ _).mp hx
  obtain ⟨v,hv,rfl⟩ := (mem_cut _ _ _ _).mp hy
  exact (mem_cut _ _ _ _).mpr ⟨u*v,level_mul I m n (Ideal.mul_mem_mul hu hv),map_mul _ _ _⟩

theorem in_cut_zero (x : A I b) : x ∈ cut I b 0 := by
  obtain ⟨y,rfl⟩ := surj I b x
  refine (mem_cut _ _ _ _).mpr ⟨y,?_,rfl⟩
  intro v s
  simp only [Nat.zero_sub,pow_zero,Ideal.one_eq_top]
  trivial

theorem in_cut_left (x : A I b) (hy : y ∈ cut I b n) : x*y ∈ cut I b n := by
  simpa using in_cut_mul (in_cut_zero x) hy

theorem in_cut_right (hx : x ∈ cut I b m) (y : A I b) : x*y ∈ cut I b m := by
  simpa only [Nat.add_zero] using in_cut_mul hx (in_cut_zero y)

theorem in_cut_scalar {a : R} (ha : a ∈ I^m) (x : A I b) : a • x ∈ cut I b m := by
  obtain ⟨y,rfl⟩ := surj I b x
  refine (mem_cut _ _ _ _).mpr ⟨a • y,?_,map_smul _ _ _⟩
  intro v s
  rw [map_smul,smul_eq_mul]
  exact (I ^ (m - s.length)).mul_mem_right _ (Ideal.pow_le_pow_right (Nat.sub_le _ _) ha)

theorem in_cut_arr (I : Ideal R) (b : Weyl.Vec R) (a : Edge) : arr I b a ∈ cut I b 1 := by
  refine (mem_cut _ _ _ _).mpr ⟨arrow a,?_,rfl⟩
  intro v s
  cases s with
  | nil => simp [coeff_arrow]
  | cons => simp [Ideal.one_eq_top]

theorem mul_ideal {a d : R} (ha : a ∈ I^m) (hd : d ∈ I^n) : a*d ∈ I^(m+n) := by
  rw [pow_add];exact Ideal.mul_mem_mul ha hd

open Edge

theorem in_cut_prod (hx : x ∈ cut I b m) (hy : y ∈ cut I b n) {k : ℕ}
    (eq : m+n=k) : x*y ∈ cut I b k := eq ▸ in_cut_mul hx hy

set_option maxHeartbeats 950000 in
theorem high_cycle (I : Ideal R) (b : Weyl.Vec R) (h : R)
    (low : ∀ i, b i ∈ I^2) : (diagram I b).z h ∈ cut I b 6 := by
  let D := diagram I b
  have ax (a : Edge) : D.X a ∈ cut I b 1 := in_cut_arr _ _ _
  have hp : D.p ∈ cut I b 2 := in_cut_prod (ax u₁) (ax u₂) rfl
  have hq : D.q ∈ cut I b 2 := in_cut_prod (ax v₂) (ax v₁) rfl
  have hr : Diagram.rp h b ∈ I^2 := (I^2).mul_mem_left h ((I^2).sub_mem (low 3) (low 4))
  have hu : D.U h ∈ cut I b 2 := (cut I b 2).add_mem
    (in_cut_prod (ax Edge.plus) (ax qplus) rfl) (in_cut_scalar hr (D.E 2))
  have hγ : Diagram.γ b ∈ I^6 := by
    have h₁ : b 0^2 ∈ I^4 := by rw [sq];exact mul_ideal (low 0) (low 0)
    have h₂ : Diagram.δ b ∈ I^4 := mul_ideal (low 3) (low 4)
    exact mul_ideal ((I^4).sub_mem h₁ h₂) ((I^2).sub_mem (low 0) (low 2))
  exact (cut I b 6).sub_mem (in_cut_prod (in_cut_mul hp hu) hq rfl) (in_cut_scalar hγ (D.E 0))


end Moment

end HigherReconstruction.D5Contact.Formal.Geometry
