import HigherReconstruction.MoserFormalAssoc

/-! Formal right integration and transport with real coefficient
compositions. No analytic existence, product formula, or inverse
hypothesis is used. -/

noncomputable section
namespace HigherReconstruction.Moser.FormalFlow
open Finset Finset.Nat

variable {k V : Type*} [Field k] [CharZero k] [AddCommGroup V] [Module k V]

def constant (v : V) (n : ℕ) : V := if n = 0 then v else 0

omit [CharZero k] in
theorem deriv_constant (v : V) : deriv (k:=k) (constant v) = 0 := by
  funext n
  simp [deriv,constant]

theorem deriv_zero_iff (a : ℕ → V) :
    deriv (k:=k) a = 0 ↔ a = constant (a 0) := by
  constructor
  · intro h
    funext n
    cases n with
    | zero => simp [constant]
    | succ n =>
      have e := congrFun h n
      change ((n+1 : ℕ) : k) • a (n+1) = 0 at e
      have hn : ((n+1 : ℕ) : k) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      simpa only [constant, if_neg (Nat.succ_ne_zero n)] using (smul_eq_zero.mp e).resolve_left hn
  · intro h
    rw [h,deriv_constant]

def leftOperator (a : Module.End k V) : Module.End k (Module.End k V) := compPair a

def rightOperator (a : Module.End k V) : Module.End k (Module.End k V) :=
  compPair.flip a

omit [CharZero k] in
theorem conv_eval (D : ℕ → Module.End k V) (v : ℕ → V) (n : ℕ) :
    convolution D v n = binConv evalPair D v n := by
  unfold convolution binConv
  conv_rhs => rw [← Finset.Nat.sum_antidiagonal_swap]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, ← Fin.sum_univ_eq_sum_range]
  rfl

omit [CharZero k] in
theorem left_conv (D g : ℕ → Module.End k V) (n : ℕ) :
    convolution (fun i => leftOperator (D i)) g n = binConv compPair D g n :=
  conv_eval (fun i => leftOperator (D i)) g n

omit [CharZero k] in
theorem right_conv (D g : ℕ → Module.End k V) (n : ℕ) :
    convolution (fun i => -rightOperator (D i)) g n = -binConv compPair g D n := by
  rw [conv_eval]
  unfold binConv
  rw [← Finset.sum_neg_distrib]
  conv_lhs => rw [← Finset.Nat.sum_antidiagonal_swap]
  apply Finset.sum_congr rfl
  intro i _
  rfl

def backward (D : ℕ → Module.End k V) : ℕ → Module.End k V :=
  solution (fun i => -rightOperator (D i)) 1

def forward (D : ℕ → Module.End k V) : ℕ → Module.End k V :=
  solution (fun i => leftOperator (D i)) 1

theorem backward_deriv (D : ℕ → Module.End k V) :
    deriv (k:=k) (backward D) = -binConv compPair (backward D) D := by
  funext n
  exact (differential _ _ n).trans (right_conv D (backward D) n)

theorem forward_deriv (D : ℕ → Module.End k V) :
    deriv (k:=k) (forward D) = binConv compPair D (forward D) := by
  funext n
  exact (differential _ _ n).trans (left_conv D (forward D) n)

omit [CharZero k] in
theorem conv_left_neg (B : Type*) [AddCommGroup B] [Module k B]
    (p : Module.End k V →ₗ[k] V →ₗ[k] B)
    (a : ℕ → Module.End k V) (b : ℕ → V) (n : ℕ) :
    binConv p (-a) b n = -binConv p a b n := by
  unfold binConv
  simp only [Pi.neg_apply, map_neg, LinearMap.neg_apply, Finset.sum_neg_distrib]

omit [CharZero k] in
theorem comp_left_neg (a b : ℕ → Module.End k V) (n : ℕ) :
    binConv compPair (-a) b n = -binConv compPair a b n := by
  unfold binConv
  simp only [Pi.neg_apply, map_neg, LinearMap.neg_apply, Finset.sum_neg_distrib]

theorem backward_forward (D : ℕ → Module.End k V) :
    binConv compPair (backward D) (forward D) = constant (1 : Module.End k V) := by
  have h : deriv (k:=k) (binConv compPair (backward D) (forward D)) = 0 := by
    funext n
    rw [product_rule, backward_deriv, forward_deriv, comp_left_neg, comp_conv_assoc, neg_add_cancel]
    rfl
  have h0 : binConv compPair (backward D) (forward D) 0 = 1 := by
    simp [binConv,backward,forward,compPair]
    rfl
  rw [deriv_zero_iff] at h
  rw [h0] at h
  exact h

theorem transport_invariant (D : ℕ → Module.End k V) (v : ℕ → V)
    (hv : deriv (k:=k) v = binConv evalPair D v) :
    binConv evalPair (backward D) v = constant (v 0) := by
  have h : deriv (k:=k) (binConv evalPair (backward D) v) = 0 := by
    funext n
    rw [product_rule, backward_deriv, hv, conv_left_neg, eval_conv_assoc, neg_add_cancel]
    rfl
  have h0 : binConv evalPair (backward D) v 0 = v 0 := by
    simp [binConv,backward,evalPair]
  rw [deriv_zero_iff] at h
  rw [h0] at h
  exact h

#print axioms backward_forward
#print axioms transport_invariant

end HigherReconstruction.Moser.FormalFlow
