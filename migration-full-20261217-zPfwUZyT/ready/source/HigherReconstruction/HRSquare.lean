import HigherReconstruction.HRDiff

/-!
# The equation lies in the ordinary square of the section ideal, not only its symbolic square
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Local
open IsLocalRing Singular V Section Height
open MvPowerSeries (X C)
universe u
variable {K : Type u} [Field K] [CharZero K] (c : K)
local notation "𝕋" => (X t : S K)
local notation "𝕏" => (X x : S K)
set_option maxRecDepth 4800
set_option maxHeartbeats 1500000



theorem section_square {f : S K} (hf : singSection c f = 0)
    (hd : ∀ j, j ≠ t → singSection c (deriv j f) = 0) :
    f ∈ (RingHom.ker (singSection c))^2 := by
  obtain ⟨l,m,n,h⟩ := section_division c f
  rw [hf,map_zero,zero_add] at h
  have read (j : V) (hj : j ≠ t) := (section_read c l m n j hj).symm.trans
    (show singSection c (deriv j (𝕏*l + relY c*m + relZ c*n)) = 0 by
      rw [←h];exact hd j hj)
  have dl : singSection c l = 0 := by simpa using read x (by decide)
  have dm : singSection c m = 0 := by simpa using read y (by decide)
  have dn : singSection c n = 0 := by simpa using read z (by decide)
  rw [h,pow_two]
  exact Ideal.add_mem _ (Ideal.add_mem _
    (Ideal.mul_mem_mul (section_x_zero c) dl)
    (Ideal.mul_mem_mul (section_y c) dm))
    (Ideal.mul_mem_mul (section_z c) dn)

theorem equation_square : H_c c ∈ (RingHom.ker (singSection c))^2 :=
  section_square c (section_H_zero c) (fun j _ => section_dH_zero c j)

theorem parameter_failure {p : Ideal (S K)} (hp : p.IsPrime) (h : equation c ≤ p) :
    At p (p^2) (H_c c) ↔ RingHom.ker (singSection c) ≤ p := by
  constructor
  · intro he
    have hf : H_c c ∈ p := h (Ideal.subset_span (by simp))
    have d := derivative_at hp hf he
    apply (ker_le_radical c).trans
    apply hp.radical_le_iff.mpr
    rw [relative,Ideal.span_le]
    intro g hg
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hg
    rcases hg with rfl|rfl|rfl|rfl
    · exact hf
    all_goals exact d _
  · intro hk
    refine ⟨1,hp.one_notMem,?_⟩
    rw [one_mul]
    exact Ideal.pow_right_mono hk 2 (equation_square c)

#print axioms section_square
#print axioms equation_square
#print axioms parameter_failure

end HigherReconstruction.D5Contact.Formal.Geometry.Local

