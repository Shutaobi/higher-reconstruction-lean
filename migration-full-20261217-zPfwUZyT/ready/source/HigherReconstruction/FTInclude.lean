import HigherReconstruction.FSMatch

/-!
# Power comparison for two central coefficient actions
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer
open Submodule
universe u
variable {R P : Type u} [CommRing R] [CommRing P]
  {A B E : Type u} [Ring A] [Ring B] [Ring E] [Algebra R A] [Algebra P E]
  {I : Ideal R} {J : Ideal P} {f : B →+* A} {g : B →+* E}


variable [Algebra R B] [Algebra P B]

theorem scalar_of_action (h : ∀ r ∈ I, algebraMap R B r ∈ scalar J B) :
    scalar I B ≤ scalar J B := by
  intro x hx
  rw [mem_scalar] at hx
  refine Submodule.smul_induction_on hx ?_ ?_
  · intro r hr y _
    rw [Algebra.smul_def]
    exact (scalar _ _).mul_mem_right _ (h r hr)
  · intro x y hx hy;exact (scalar _ _).add_mem hx hy

theorem action_powers (h : ∀ r ∈ I, algebraMap R B r ∈ scalar J B)
    (n : ℕ) : scalar (I^n) B ≤ scalar (J^n) B := by
  apply scalar_of_action
  intro r hr
  induction n generalizing r with
  | zero =>
    simpa only [one_smul] using scalar_smul (show (1 : P) ∈ J^0 by simp) (algebraMap R B r)
  | succ n ih =>
    rw [pow_succ] at hr ⊢
    refine Submodule.smul_induction_on hr ?_ ?_
    · intro a ha b hb
      rw [smul_eq_mul,map_mul]
      exact scalar_product (ih _ ha) (h b hb)
    · intro x y hx hy
      rw [map_add];exact (scalar _ _).add_mem hx hy

#print axioms action_powers
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer

