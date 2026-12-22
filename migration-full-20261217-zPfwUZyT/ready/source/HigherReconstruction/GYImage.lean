import HigherReconstruction.GXRadical

/-!
# Radical powers along surjective ring maps with radical-preserving image
-/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Jacobi
open HigherReconstruction.CompletedFiltration
open HigherReconstruction.Moser
open HigherReconstruction.CompletedPathProduct (sumCuts sumCuts_congr sumCuts_zero
  sumCuts_only_first wordDegree sumCuts_add sumCuts_mul_left sumCuts_mul_right)
open scoped TensorProduct Classical
universe u
variable {k J : Type u} [Field k]

variable {A B : Type u} [Ring A] [Ring B]

/-- No commutativity: use the left ideal product and the two-sided Jacobson radical. -/
theorem image_powers (ρ : A →+* B) (hs : Function.Surjective ρ)
    (hr : ∀ b : B, b ∈ Ring.jacobson B ↔ ∃ a ∈ Ring.jacobson A, ρ a = b) (n : ℕ) (b : B) :
    b ∈ (Ring.jacobson B)^n ↔ ∃ a ∈ (Ring.jacobson A)^n, ρ a = b := by
  induction n generalizing b with
  | zero =>
    rw [Submodule.pow_zero,Submodule.pow_zero,Ideal.one_eq_top,Ideal.one_eq_top]
    exact ⟨fun _ => let ⟨a,ha⟩ := hs b; ⟨a,Submodule.mem_top,ha⟩,fun _ => Submodule.mem_top⟩
  | succ n ih =>
    rw [Ideal.IsTwoSided.pow_succ,Ideal.IsTwoSided.pow_succ]
    constructor
    · intro hb
      refine Submodule.mul_induction_on hb ?_ ?_
      · intro x hx y hy
        obtain ⟨a,ha,rfl⟩ := (hr x).mp hx
        obtain ⟨b,hb,rfl⟩ := (ih y).mp hy
        exact ⟨a*b,Ideal.mul_mem_mul ha hb,map_mul _ _ _⟩
      · intro x y hx hy
       
        obtain ⟨a,ha,rfl⟩ := hx
        obtain ⟨b,hb,rfl⟩ := hy
        exact ⟨a+b,add_mem ha hb,map_add _ _ _⟩
    · rintro ⟨a,ha,rfl⟩
      refine Submodule.mul_induction_on ha ?_ ?_
      · intro x hx y hy
        rw [map_mul]
        exact Ideal.mul_mem_mul ((hr _).mpr ⟨x,hx,rfl⟩) ((ih _).mpr ⟨y,hy,rfl⟩)
      · intro x y hx hy
        rw [map_add];exact add_mem hx hy

#print axioms image_powers
end HigherReconstruction.PCDual.GZ.Jacobi
