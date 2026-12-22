import HigherReconstruction.MoserFormalAlgFlow

/-! A contact flow is a semilinear flow, not an additional promise that the
scalar correction can be integrated. A pair D,L obeying the module Leibniz
rule yields a pair of backward maps obeying the corresponding product law. -/

noncomputable section
namespace HigherReconstruction.ContactFormal
open Finset Finset.Nat
open HigherReconstruction.Moser.FormalFlow

variable {k V : Type*} [Field k] [CharZero k] [AddCommGroup V] [Module k V]

theorem backward_twisted_product (B : V →ₗ[k] V →ₗ[k] V) (D L : ℕ → Module.End k V)
    (hDL : ∀ n x y, L n (B x y) = B (D n x) y + B x (L n y)) :
    ∀ n x y, backward L n (B x y) =
      binConv B (runAt (backward D) x) (runAt (backward L) y) n := by
  let G := backward D
  let H := backward L
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      intro x y
      change H 0 (B x y) = _
      simp [H,backward,binConv,runAt]
    | succ n =>
      intro x y
      let c : k := ((n+1 : ℕ) : k)
      have hc : c ≠ 0 := by
        dsimp [c]
        exact_mod_cast Nat.succ_ne_zero n
      apply (smul_right_injective V hc)
      change deriv (k:=k) (runAt H (B x y)) n =
        deriv (k:=k) (binConv B (runAt G x) (runAt H y)) n
      rw [product_rule]
      dsimp only [G,H]
      rw [backward_run_deriv, backward_run_deriv, backward_run_deriv, bin_neg_left, bin_neg_right]
      have reassoc (g l d : ℕ → Module.End k V) :
          binConv B (binConv evalPair g (runAt d x)) (runAt l y) n =
            ∑ p ∈ antidiagonal n, binConv B (runAt g (d p.2 x)) (runAt l y) p.1 := by
        unfold binConv runAt
        simp only [map_sum, LinearMap.sum_apply, evalPair, LinearMap.id_coe, id_eq]
        conv_lhs => rw [antidiagonal_assoc n (fun i j z => B (g i (d j x)) (l z y))]
        conv_rhs => rw [antidiagonal_assoc n (fun i z j => B (g i (d j x)) (l z y))]
        apply Finset.sum_congr rfl
        intro p _
        conv_lhs => rw [← Finset.Nat.sum_antidiagonal_swap]
        rfl
      have reassoc₂ (g l d : ℕ → Module.End k V) :
          binConv B (runAt g x) (binConv evalPair l (runAt d y)) n =
            ∑ p ∈ antidiagonal n, binConv B (runAt g x) (runAt l (d p.2 y)) p.1 := by
        unfold binConv runAt
        simp only [map_sum, evalPair, LinearMap.id_coe, id_eq]
        exact (antidiagonal_assoc n (fun i j k => B (g i x) (l j (d k y)))).symm
      rw [reassoc, reassoc₂]
      change - binConv evalPair H (runAt L (B x y)) n =
        -(∑ p ∈ antidiagonal n, binConv B (runAt G (D p.2 x)) (runAt H y) p.1) +
        -(∑ p ∈ antidiagonal n, binConv B (runAt G x) (runAt H (L p.2 y)) p.1)
      rw [← neg_add, ← Finset.sum_add_distrib]
      congr 1
      unfold binConv at ⊢
      apply Finset.sum_congr rfl
      intro p hp
      have hn : p.1 < n+1 := by
        have := mem_antidiagonal.mp hp
        omega
      change H p.1 (L p.2 (B x y)) = _
      rw [hDL, map_add]
      exact congrArg₂ (· + ·) (ih p.1 hn (D p.2 x) y) (ih p.1 hn x (L p.2 y))

#print axioms backward_twisted_product
end HigherReconstruction.ContactFormal
