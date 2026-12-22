import HigherReconstruction.XZBarComparison

/-!
# Strong deformation retract: all side conditions and all signs

First replace fill by h=K fill K on the normalized bar. Then h d h
is a square-zero signed bimodule homotopy killing J on the right and
killed by the reverse map on the left.
-/

noncomputable section
namespace HigherReconstruction.AbsoluteFixture.Shuffle.Reverse
open Finsupp XZ
universe u
variable {k : Type u} [Field k]

def sandwich : Outer k →ₗ[k] Outer k := K.comp (fill.comp K)
theorem sandwich_apply (v : Outer k) : sandwich v = K (fill (K v)) := rfl

theorem clean_sandwich {n : ℕ} {v : Outer k} (hv : Clean n v) :
    Clean (n+1) (sandwich v) := clean_K (clean_fill (clean_K hv))

theorem gr_sandwich {i : ℤ} {v : Outer k} (hv : Gr outerDeg i v) :
    Gr outerDeg (i-1) (sandwich v) := gr_K (gr_fill (gr_K hv))

theorem sandwich_left (a : ℤ) (v : Outer k) : sandwich (ol a v) = sgn k a • ol a (sandwich v) := by
  rw [sandwich_apply,sandwich_apply,K_left,fill_left,map_smul,K_left]
theorem sandwich_right (a : ℤ) (v : Outer k) : sandwich (ort a v) = sgn k a • ort a (sandwich v) := by
  rw [sandwich_apply,sandwich_apply,K_right,fill_right,map_smul,K_right]

@[simp] theorem sandwich_K (v : Outer k) : sandwich (K v) = sandwich v := by
  rw [sandwich_apply,K_K];rfl
@[simp] theorem K_sandwich (v : Outer k) : K (sandwich v) = sandwich v := by
  rw [sandwich_apply,K_K]

theorem sandwich_id {n : ℕ} {v : Outer k} (hv : Clean n v) :
    barDiff (sandwich v) + sandwich (barDiff v) = K v := by
  rw [sandwich_apply,sandwich_apply,← K_chain,K_chain v,← map_add,
    ← comm_apply,comm_eq (clean_K hv),K_K,K_K]

theorem diff_sandwich_diff {n : ℕ} {v : Outer k} (hv : Clean n v) :
    barDiff (sandwich (barDiff v)) = K (barDiff v) := by
  have h := sandwich_id (clean_diff hv)
  rw [diff_sq hv,map_zero,add_zero] at h
  exact h

theorem middle_zero {n : ℕ} {v : Outer k} (hv : Clean n v) :
    barDiff (sandwich (sandwich (barDiff v))) = 0 := by
  have h := sandwich_id (clean_sandwich (clean_diff hv))
  rw [diff_sandwich_diff hv,sandwich_K,K_sandwich] at h
  exact add_right_cancel (h.trans (zero_add _).symm)

def strong : Outer k →ₗ[k] Outer k := sandwich.comp (barDiff.comp sandwich)
theorem strong_apply (v : Outer k) : strong v = sandwich (barDiff (sandwich v)) := rfl

theorem clean_strong {n : ℕ} {v : Outer k} (hv : Clean n v) :
    Clean (n+1) (strong v) := clean_sandwich (clean_diff (clean_sandwich hv))

theorem gr_strong {i : ℤ} {v : Outer k} (hv : Gr outerDeg i v) :
    Gr outerDeg (i-1) (strong v) := by
  have h := gr_sandwich (gr_barDiff (gr_sandwich hv))
  rw [sub_add_cancel] at h
  exact h

theorem strong_left (a : ℤ) (v : Outer k) :
    strong (ol a v) = sgn k a • ol a (strong v) := by
  rw [strong_apply,strong_apply,sandwich_left,map_smul,ol_diff,sgn_twice,sandwich_left]
theorem strong_right (a : ℤ) (v : Outer k) :
    strong (ort a v) = sgn k a • ort a (strong v) := by
  rw [strong_apply,strong_apply,sandwich_right,map_smul,ort_diff,sgn_twice,sandwich_right]

theorem strong_square {n : ℕ} {v : Outer k} (hv : Clean n v) :
    strong (strong v) = 0 := by
  rw [strong_apply,strong_apply,middle_zero (clean_sandwich hv),map_zero]

theorem reverse_strong (v : Outer k) : outerRev (strong v) = 0 := by
  rw [strong_apply,sandwich_apply,reverse_K]
theorem strong_J (i : ℤ) (x : P k) : strong (J i x) = 0 := by
  simp [strong_apply,sandwich_apply]

theorem strong_id {n : ℕ} {v : Outer k} (hv : Clean n v) :
    barDiff (strong v) + strong (barDiff v) = K v := by
  rw [strong_apply,strong_apply,diff_sandwich_diff (clean_sandwich hv),diff_sandwich_diff hv,
    K_chain,K_sandwich,sandwich_K,sandwich_id hv]

theorem strong_retract {n : ℕ} {i : ℤ} {v : Outer k}
    (hv : Clean n v) (hg : Gr outerDeg i v) :
    barDiff (strong v) + strong (barDiff v) = v - J i (outerRev v) ∧
    outerRev (strong v) = 0 ∧ strong (strong v) = 0 ∧
    (∀ x : P k, strong (J i x) = 0) ∧ (∀ x : P k, outerRev (J i x) = x) := by
  rw [strong_id hv,K_apply,proj_gr hg]
  exact ⟨rfl,reverse_strong _,strong_square hv,strong_J _,reverse_J _⟩

#print axioms strong_retract
#print axioms strong_left
#print axioms strong_right
#print axioms clean_strong
#print axioms gr_strong
end HigherReconstruction.AbsoluteFixture.Shuffle.Reverse
