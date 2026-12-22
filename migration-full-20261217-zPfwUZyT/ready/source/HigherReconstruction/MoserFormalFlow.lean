import HigherReconstruction.MoserJetChevalley

/-! Formal power-series integration of a homogeneous time-dependent
linear operator by coefficients. This is not an assumed convergence
claim; the solution and uniqueness are both explicit. -/

noncomputable section
namespace HigherReconstruction.Moser.FormalFlow

variable {k V : Type*} [Field k] [CharZero k] [AddCommGroup V] [Module k V]

def convolution (D : ℕ → Module.End k V) (v : ℕ → V) (n : ℕ) : V :=
  ∑ j : Fin (n+1), D (n - j.val) (v j.val)

def solution (D : ℕ → Module.End k V) (v₀ : V) (n : ℕ) : V :=
  match n with
  | 0 => v₀
  | n+1 =>
    ((n+1 : ℕ) : k)⁻¹ •
      (∑ j : Fin (n+1), D (n - j.val) (solution D v₀ j.val))
termination_by n
decreasing_by exact j.isLt

omit [CharZero k] in
@[simp] theorem solution_zero (D : ℕ → Module.End k V) (v₀ : V) :
    solution D v₀ 0 = v₀ := by rw [solution]

omit [CharZero k] in
theorem solution_succ (D : ℕ → Module.End k V) (v₀ : V) (n : ℕ) :
    solution D v₀ (n+1) =
      ((n+1 : ℕ) : k)⁻¹ • convolution D (solution D v₀) n := by
  rw [solution, convolution]

theorem differential (D : ℕ → Module.End k V) (v₀ : V) (n : ℕ) :
    ((n+1 : ℕ) : k) • solution D v₀ (n+1) = convolution D (solution D v₀) n := by
  rw [solution_succ, smul_smul, mul_inv_cancel₀ (by exact_mod_cast Nat.succ_ne_zero n), one_smul]

theorem uniqueness (D : ℕ → Module.End k V) (v₀ : V) (v : ℕ → V)
    (h0 : v 0 = v₀)
    (hv : ∀ n, ((n+1 : ℕ) : k) • v (n+1) = convolution D v n) :
    v = solution D v₀ := by
  funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => rw [solution_zero]; exact h0
    | succ n =>
      have hn : ((n+1 : ℕ) : k) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      have ev := congrArg (fun z : V => ((n+1 : ℕ) : k)⁻¹ • z) (hv n)
      dsimp only at ev
      rw [smul_smul, inv_mul_cancel₀ hn, one_smul] at ev
      rw [ev, solution_succ]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      rw [ih j j.isLt]

#print axioms differential
#print axioms uniqueness

end HigherReconstruction.Moser.FormalFlow
