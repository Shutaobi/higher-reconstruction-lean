import HigherReconstruction.D5GeoMomentCorners
import HigherReconstruction.D5GeoStrip

/-! # Centrality criterion at vertex 1, including infinite series -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry

namespace Moment
open CompletedQuotient
open CompletedGinzburg (finish finish_append composable_append)
open CompletedPathProduct (coeffs sumCuts sumCuts_only_first sumCuts_only_last)

variable {R : Type*} [CommRing R]
open Edge

theorem src_zero (a : Edge) : src a = 0 ↔ a = u₁ := by
  cases a <;> decide

theorem dst_zero (a : Edge) : src (rev a) = 0 ↔ a = v₁ := by
  cases a <;> decide

theorem row (x : Paths R) :
    e 0 * x = coeff (R:=R) 0 [] x • e 0 + arrow u₁ * lstrip u₁ x := by
  apply ext
  intro v s
  rw [left,map_add,map_smul,coeff_e,smul_eq_mul]
  cases s with
  | nil =>
    rw [coeff_mul,sumCuts,coeff_arrow]
    by_cases h : v = 0 <;> simp [h]
  | cons a w =>
    simp only [List.cons_ne_nil,and_false,if_false,mul_zero,zero_add]
    by_cases h : a = u₁
    · subst a
      rw [left_nonempty]
      by_cases hv : v = 0
      · rw [if_pos hv]
      · rw [if_neg hv,coeff_zero x v (u₁::w) fun hw => hv hw.1.symm]
    · rw [prepend,if_neg (show ¬(v = src u₁ ∧ a = u₁) from fun he => h he.2)]
      split
      · next he =>
        subst v
        exact coeff_zero x 0 (a::w) fun hw => h ((src_zero a).mp hw.1)
      · rfl

theorem col (x : Paths R) :
    x * e 0 = coeff (R:=R) 0 [] x • e 0 + rstrip v₁ x * arrow v₁ := by
  apply ext
  intro v s
  rw [right,map_add,map_smul,coeff_e,smul_eq_mul]
  induction s using List.reverseRecOn with
  | nil =>
    rw [coeff_mul,sumCuts,coeff_arrow]
    by_cases h : v = 0 <;> simp [h,finish]
  | append_singleton w a _ =>
    have hf : finish D v (w++[a]) = src (rev a) := by rw [finish_append];rfl
    have hn : w ++ [a] ≠ [] := by simp
    simp only [hf,dst_zero,hn,and_false,if_false,mul_zero,zero_add]
    by_cases h : a = v₁
    · subst a; rw [if_pos rfl,right_nonempty]
    · rw [if_neg h,append,if_neg fun he => h he.2]

variable {I : Ideal R} {b : Weyl.Vec R}

set_option maxHeartbeats 620000 in
theorem central_iff (z : A I b) (l : vtx I b 0*z=z) (r : z*vtx I b 0=z) :
    (∀ y, z*y=y*z) ↔ z*arr I b u₁=0 ∧ arr I b v₁*z=0 := by
  constructor
  · intro c
    constructor
    · rw [c,← l,← mul_assoc,arr_vtx,if_neg (show (0:V) ≠ src (rev u₁) by decide),zero_mul]
    · rw [← c,← r,mul_assoc,vtx_arr,if_neg (show (0:V) ≠ src v₁ by decide),mul_zero]
  · rintro ⟨hu,hv⟩ y
    obtain ⟨x,rfl⟩ := surj I b y
    calc
      _ = z * π I b (e 0*x) := by rw [map_mul,← mul_assoc,show π I b (e 0) = vtx I b 0 from rfl,r]
      _ = coeff (R:=R) 0 [] x • z := by
        rw [row,map_add,map_smul,map_mul,mul_add,mul_smul_comm,← mul_assoc,
          show π I b (e 0) = vtx I b 0 from rfl,r,arr_apply,hu,zero_mul,add_zero]
      _ = π I b (x*e 0) * z := by
        rw [col,map_add,map_smul,map_mul,add_mul,smul_mul_assoc,mul_assoc,
          show π I b (e 0) = vtx I b 0 from rfl,l,arr_apply,hv,mul_zero,add_zero]
      _ = _ := by rw [map_mul,mul_assoc,show π I b (e 0) = vtx I b 0 from rfl,l]


end Moment

end HigherReconstruction.D5Contact.Formal.Geometry
