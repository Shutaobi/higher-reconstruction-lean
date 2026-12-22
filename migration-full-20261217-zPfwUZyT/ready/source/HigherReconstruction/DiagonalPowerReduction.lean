import HigherReconstruction.DiagonalPowerBoxes

/-!
# Actual quotient modules and degreewise gluing for §2
No completion of an ungraded Laurent-polynomial direct sum is asserted.
-/

namespace HigherReconstruction.DiagonalPowerBoxes
noncomputable section
open MvPowerSeries

variable {A J E B : Type*} [CommRing A] [AddCommGroup E] [Module (R A J) E]

def cut (A : Type*) [CommRing A] (E : Type*) [AddCommGroup E] (s : Finset J)
    [Module (R A J) E] (r : ℕ) : Submodule (R A J) E :=
  powers A s r • (⊤ : Submodule (R A J) E)

@[simp] theorem cut_empty (r : ℕ) : cut A E (∅ : Finset J) r = ⊥ := by
  simp [cut]

theorem cut_insert [DecidableEq J] (s : Finset J) (i : J) (r : ℕ) (x : E) :
    x ∈ cut A E (insert i s) r ↔ ∃ w : E, x - ((X i : R A J)^(r+1)) • w ∈ cut A E s r := by
  rw [cut, powers_insert, Submodule.sup_smul, Submodule.ideal_span_singleton_smul,
    Submodule.mem_sup]
  constructor
  · rintro ⟨u, hu, v, hv, rfl⟩
    obtain ⟨w, _, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hu
    exact ⟨w, by rw [add_sub_cancel_left]; exact hv⟩
  · rintro ⟨w, hw⟩
    exact ⟨_, (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr
      ⟨w, Submodule.mem_top, rfl⟩, _, hw, add_sub_cancel _ _⟩

theorem cut_descending (s : Finset J) {r t : ℕ} (hrt : r ≤ t) :
    cut A E s t ≤ cut A E s r := by
  exact Submodule.smul_mono (descending _ hrt) le_rfl

theorem cut_map {E' : Type*} [AddCommGroup E'] [Module (R A J) E']
    (d : E →ₗ[R A J] E') (s : Finset J) (r : ℕ) {x : E} (hx : x ∈ cut A E s r) :
    d x ∈ cut A E' s r := by
  refine Submodule.smul_induction_on (p := fun x => d x ∈ cut A E' s r) hx ?_ ?_
  · intro c hc y _
    rw [map_smul]
    exact Submodule.smul_mem_smul hc Submodule.mem_top
  · intro u v hu hv
    rw [map_add]
    exact Submodule.add_mem _ hu hv

variable [Fintype B] (b : Module.Basis B (R A J) E)
include b

theorem mem_cut (s : Finset J) (r : ℕ) (x : E) :
    x ∈ cut A E s r ↔ ∀ j, b.equivFun x j ∈ powers A s r := by
  constructor
  · intro hx j
    refine Submodule.smul_induction_on
      (p := fun x => b.equivFun x j ∈ powers A s r) hx ?_ ?_
    · intro c hc y _
      rw [map_smul, Pi.smul_apply, smul_eq_mul]
      exact Ideal.mul_mem_right _ _ hc
    · intro u v hu hv
      rw [map_add, Pi.add_apply]
      exact Submodule.add_mem _ hu hv
  · intro h
    rw [← b.sum_repr x]
    exact Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem_smul (show (b.repr x) j ∈ powers A s r from h j) Submodule.mem_top

theorem cut_regular (s : Finset J) (r : ℕ) {i : J} (hi : i ∉ s) (x : E)
    (hx : ((X i : R A J)^(r+1)) • x ∈ cut A E s r) : x ∈ cut A E s r := by
  rw [mem_cut b] at hx ⊢
  intro j
  apply regular _ _ hi
  simpa only [map_smul, Pi.smul_apply, smul_eq_mul] using hx j

variable [Fintype J]

theorem cut_separated (x : E) (hx : ∀ r, x ∈ cut A E (Finset.univ : Finset J) r) :
    x = 0 := by
  apply b.equivFun.injective
  rw [map_zero]
  exact funext fun j => separated _ fun r => (mem_cut b _ _ _).mp (hx r) j

theorem cut_glue (x : ℕ → E)
    (hx : ∀ r, x (r+1) - x r ∈ cut A E (Finset.univ : Finset J) r) :
    ∃ y : E, ∀ r, y - x r ∈ cut A E (Finset.univ : Finset J) r := by
  have ht (j : B) := glue (fun r => b.equivFun (x r) j) (by
    intro r
    simpa only [map_sub, Pi.sub_apply] using (mem_cut b _ _ _).mp (hx r) j)
  choose z hz using ht
  refine ⟨b.equivFun.symm z, fun r => (mem_cut b _ _ _).mpr ?_⟩
  intro j
  rw [map_sub, Pi.sub_apply, LinearEquiv.apply_symm_apply]
  exact hz j r

#print axioms cut_regular
#print axioms cut_glue

end
end HigherReconstruction.DiagonalPowerBoxes

