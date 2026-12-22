import HigherReconstruction.GYImage
import HigherReconstruction.GYHead

/-!
# The noncommutative radical-adic topology is the word-length topology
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

theorem Van.add {x y : Free k J} {n : ℕ} (hx : Van n x) (hy : Van n y) :
    Van n (x+y) := by
  intro w hw
  rw [map_add,hx _ hw,hy _ hw,zero_add]

theorem Van.sub {x y : Free k J} {n : ℕ} (hx : Van n x) (hy : Van n y) :
    Van n (x-y) := by
  intro w hw
  rw [map_sub,hx _ hw,hy _ hw,sub_zero]

theorem Van.mono {x : Free k J} {n m : ℕ} (hx : Van n x) (h : m ≤ n) :
    Van m x := fun w hw => hx w (lt_of_lt_of_le hw h)

variable [Fintype J]

theorem power_iff (n : ℕ) (x : Free k J) :
    x ∈ (Ring.jacobson (Free k J))^n ↔ Van n x := by
  induction n generalizing x with
  | zero =>
    rw [Submodule.pow_zero,Ideal.one_eq_top]
    exact ⟨fun _ => Van.zero x,fun _ => Submodule.mem_top⟩
  | succ n ih =>
    rw [Ideal.IsTwoSided.pow_succ]
    constructor
    · intro hx
      refine Submodule.mul_induction_on hx ?_ ?_
      · intro y hy z hz
        rw [Nat.add_comm]
        exact ((free_radical _).mp hy).prod ((ih _).mp hz)
      · exact fun _ _ hy hz => hy.add hz
    · intro hx
      rw [decompose (hx.mono (show 1 ≤ n+1 by omega))]
      refine Submodule.sum_mem _ ?_
      intro a _
      exact Ideal.mul_mem_mul ((free_radical _).mpr (letter_order k a))
        ((ih _).mpr (tail_van hx a))

theorem jac_power {W : Series k J} (h : Normal (bouquet J) W) (n : ℕ) (x : JacRing W) :
    x ∈ (Ring.jacobson (JacRing W))^n ↔ ∃ y : Free k J, Van n y ∧ πFree W y = x := by
  have hr : ∀ b, b ∈ Ring.jacobson (JacRing W) ↔
      ∃ a ∈ Ring.jacobson (Free k J), πFree W a = b := by
    intro b
    simp only [free_radical,image_radical h]
  exact (image_powers (πFree W).toRingHom (πFree_surjective W) hr n x).trans
    (by simp only [power_iff];rfl)

#print axioms power_iff
#print axioms jac_power
end HigherReconstruction.PCDual.GZ.Jacobi
