import HigherReconstruction.ContactAdicComplete

/-! Remark 3.3: exact last scalar-flow step, conditional on absence of the Euler term.
This is *not* a replacement for the relative period-linear formality comparison:
a relative transfer, HKR and DR path are needed to obtain this premise from a
period-ring-linear actual primitive dg comparison. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.Adic.Path
open Ideal Finset Finset.Nat
open HigherReconstruction.Moser.FormalFlow

variable {k A : Type*} [Field k] [CharZero k] [CommRing A] [Algebra k A]
    {I : Ideal A} {x y : A} (P : Path (k:=k) I x y)
set_option maxHeartbeats 1200000

omit [CharZero k] in
/-- The same finite jet time bound used by the contact endpoint, specialized
to its actual untwisted derivation. -/
private theorem pure_backward_bound33 (n : ℕ) :
    ∀ j, P.timeBound n < j → backward (P.Dcut n) j = 0 := by
  let F := fun p => ((barIdeal I n ^ p : Ideal (Quot I n)) : Submodule _ _).restrictScalars k
  have hf : F 0 = ⊤ := by
    apply le_antisymm le_top
    intro a _
    change a ∈ barIdeal I n ^ 0
    simp
  have hz : F (n+1) = ⊥ := by
    ext a
    change a ∈ barIdeal I n ^ (n+1) ↔ a = 0
    rw [pow_succ, barIdeal_pow_zero, Ideal.bot_mul, Submodule.mem_bot]
  exact backward_has_bound F hf (fun p a ha => Ideal.pow_le_pow_right (Nat.le_succ p) ha)
    (P.Dcut n) (P.d n) (P.Dcut_poly n) (P.Dcut_raises n) n hz

variable [IsAdicComplete I A]

/-- On the actual power-ideal tower, a scalar flow with no Euler coefficient
has a genuine coordinate-change endpoint (not just a contact endpoint
up to an unknown unit). The canonical multiplier of each jet is exactly 1. -/
theorem complete_right_of_zero_euler33 (hb : ∀ j, P.b j = 0) :
    ∃ g : A ≃ₐ[k] A,
      (∀ p a, a ∈ I^p → g a-a ∈ I^(p+1)) ∧ g x = y := by
  choose g u graise usmall eq eqg equ using (fun n : ℕ => actual_cut_equiv P n)
  have he (n : ℕ) : P.Lcut n = P.Dcut n := by
    funext j
    simp [Lcut, twisted, bcut, hb j]
  have u1 (n : ℕ) : (u n).val = 1 := by
    rw [equ, he n, ← eqg n 1, map_one]
  let T : Tower (k:=k) I :=
    ⟨g, fun m n h a => by
      rw [eqg,eqg]
      exact endAt_natural (drop (k:=k) I h).toLinearMap (P.Dcut n) (P.Dcut m)
        (P.Dcut_natural h) (P.timeBound n) (P.timeBound m)
        (pure_backward_bound33 P n) (pure_backward_bound33 P m) a⟩
  refine ⟨T.assemble, ?_, ?_⟩
  · intro p a ha
    apply (Ideal.Quotient.eq_zero_iff_mem (I:=I^(p+1))).mp
    change cut (k:=k) I (p+1) (T.assemble a - a) = 0
    rw [map_sub, T.assemble_spec]
    have hh := graise (p+1) p (cut (k:=k) I (p+1) a) (cut_mem_barIdeal_pow I ha)
    rwa [barIdeal_pow_zero, Submodule.mem_bot] at hh
  · apply cut_separates (k:=k) I
    intro n
    rw [T.assemble_spec]
    have hh := eq n
    rw [u1 n, mul_one] at hh
    exact hh

#print axioms complete_right_of_zero_euler33
end HigherReconstruction.ContactFormal.Adic.Path
