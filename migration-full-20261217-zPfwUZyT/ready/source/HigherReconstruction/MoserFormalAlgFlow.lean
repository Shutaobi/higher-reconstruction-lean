import HigherReconstruction.MoserFormalTransport

/-! A formal right flow of actual derivations preserves the bilinear
multiplication it acts on. The defect recurrence is checked coefficient
by coefficient; it is not assumed to be an algebra map. -/

noncomputable section
namespace HigherReconstruction.Moser.FormalFlow
open Finset Finset.Nat

variable {k V : Type*} [Field k] [CharZero k] [AddCommGroup V] [Module k V]

def runAt (g : ℕ → Module.End k V) (x : V) : ℕ → V := fun n => g n x

omit [CharZero k] in
theorem deriv_runAt (g : ℕ → Module.End k V) (x : V) :
    deriv (k:=k) (runAt g x) = runAt (deriv (k:=k) g) x := rfl

omit [CharZero k] in
theorem conv_apply (a b : ℕ → Module.End k V) (x : V) (n : ℕ) :
    binConv compPair a b n x = binConv evalPair a (runAt b x) n := by
  unfold binConv
  simp only [LinearMap.sum_apply]
  rfl

omit [CharZero k] in
theorem bin_left_reassociate (B : V →ₗ[k] V →ₗ[k] V)
    (g d : ℕ → Module.End k V) (x y : V) (n : ℕ) :
    binConv B (binConv evalPair g (runAt d x)) (runAt g y) n =
      ∑ p ∈ antidiagonal n, binConv B (runAt g (d p.2 x)) (runAt g y) p.1 := by
  unfold binConv runAt
  simp only [map_sum, LinearMap.sum_apply, evalPair, LinearMap.id_coe, id_eq]
  conv_lhs => rw [antidiagonal_assoc n (fun i j z => B (g i (d j x)) (g z y))]
  conv_rhs => rw [antidiagonal_assoc n (fun i z j => B (g i (d j x)) (g z y))]
  apply Finset.sum_congr rfl
  intro p _
  conv_lhs => rw [← Finset.Nat.sum_antidiagonal_swap]
  rfl

omit [CharZero k] in
theorem bin_right_reassociate (B : V →ₗ[k] V →ₗ[k] V)
    (g d : ℕ → Module.End k V) (x y : V) (n : ℕ) :
    binConv B (runAt g x) (binConv evalPair g (runAt d y)) n =
      ∑ p ∈ antidiagonal n, binConv B (runAt g x) (runAt g (d p.2 y)) p.1 := by
  unfold binConv runAt
  simp only [map_sum, evalPair, LinearMap.id_coe, id_eq]
  exact (antidiagonal_assoc n (fun i j k => B (g i x) (g j (d k y)))).symm

omit [CharZero k] in
theorem bin_neg_left (B : V →ₗ[k] V →ₗ[k] V) (a b : ℕ → V) (n : ℕ) :
    binConv B (-a) b n = -binConv B a b n := by
  unfold binConv
  simp only [Pi.neg_apply, map_neg, LinearMap.neg_apply, Finset.sum_neg_distrib]

omit [CharZero k] in
theorem bin_neg_right (B : V →ₗ[k] V →ₗ[k] V) (a b : ℕ → V) (n : ℕ) :
    binConv B a (-b) n = -binConv B a b n := by
  unfold binConv
  simp only [Pi.neg_apply, map_neg, Finset.sum_neg_distrib]

theorem backward_run_deriv (D : ℕ → Module.End k V) (x : V) :
    deriv (k:=k) (runAt (backward D) x) = -binConv evalPair (backward D) (runAt D x) := by
  rw [deriv_runAt, backward_deriv]
  funext n
  simp only [runAt, Pi.neg_apply, LinearMap.neg_apply]
  rw [conv_apply]

theorem backward_product (B : V →ₗ[k] V →ₗ[k] V) (D : ℕ → Module.End k V)
    (hD : ∀ n x y, D n (B x y) = B (D n x) y + B x (D n y)) :
    ∀ n x y, backward D n (B x y) =
      binConv B (runAt (backward D) x) (runAt (backward D) y) n := by
  let g := backward D
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      intro x y
      change g 0 (B x y) = _
      simp [g,backward,binConv,runAt]
    | succ n =>
      intro x y
      let c : k := ((n+1 : ℕ) : k)
      have hc : c ≠ 0 := by
        dsimp [c]
        exact_mod_cast Nat.succ_ne_zero n
      apply (smul_right_injective V hc)
      change deriv (k:=k) (runAt g (B x y)) n =
        deriv (k:=k) (binConv B (runAt g x) (runAt g y)) n
      rw [product_rule]
      dsimp only [g]
      rw [backward_run_deriv, backward_run_deriv, backward_run_deriv,
        bin_neg_left, bin_neg_right, bin_left_reassociate, bin_right_reassociate]
      change - binConv evalPair g (runAt D (B x y)) n =
        -(∑ p ∈ antidiagonal n, binConv B (runAt g (D p.2 x)) (runAt g y) p.1) +
        -(∑ p ∈ antidiagonal n, binConv B (runAt g x) (runAt g (D p.2 y)) p.1)
      rw [← neg_add, ← Finset.sum_add_distrib]
      congr 1
      unfold binConv at ⊢
      apply Finset.sum_congr rfl
      intro p hp
      have hn : p.1 < n+1 := by
        have := mem_antidiagonal.mp hp
        omega
      change g p.1 (D p.2 (B x y)) = _
      rw [hD, map_add]
      exact congrArg₂ (· + ·) (ih p.1 hn (D p.2 x) y) (ih p.1 hn x (D p.2 y))

#print axioms backward_product
end HigherReconstruction.Moser.FormalFlow
