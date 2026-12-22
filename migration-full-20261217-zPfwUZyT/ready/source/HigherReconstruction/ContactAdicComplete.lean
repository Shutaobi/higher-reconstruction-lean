import HigherReconstruction.ContactAdicPath

/-! Actual contact lemma for a polynomial-at-each-order path on a complete
commutative k-algebra: the unit and automorphism are constructed. -/

noncomputable section
namespace HigherReconstruction.ContactFormal.Adic.Path

open Ideal Finset Finset.Nat
open HigherReconstruction.Moser.FormalFlow

variable {k A : Type*} [Field k] [CharZero k] [CommRing A] [Algebra k A]
variable {I : Ideal A} {x y : A} (P : Path (k:=k) I x y)

def timeBound (n : ℕ) : ℕ := n*(P.d n+1)

private theorem cut_nil (n : ℕ) : barIdeal I n ^ (n+1) = ⊥ := by
  rw [pow_succ, barIdeal_pow_zero, Ideal.bot_mul]

omit [CharZero k] in
private theorem cut_bound (n : ℕ) (E : ℕ → Module.End k (Quot I n))
    (poly : ∀ j, P.d n < j → E j = 0)
    (raise : ∀ j p a, a ∈ barIdeal I n ^ p → E j a ∈ barIdeal I n ^ (p+1)) :
    ∀ j, P.timeBound n < j → backward E j = 0 := by
  let F := fun p => ((barIdeal I n ^ p : Ideal (Quot I n)) : Submodule _ _).restrictScalars k
  have hf : F 0 = ⊤ := by
    apply le_antisymm le_top
    intro a _
    change a ∈ barIdeal I n ^ 0
    simp
  have hz : F (n+1) = ⊥ := by
    ext a
    change a ∈ barIdeal I n ^ (n+1) ↔ a = 0
    rw [cut_nil (I:=I) n, Submodule.mem_bot]
  exact backward_has_bound F hf (fun p a ha => Ideal.pow_le_pow_right (Nat.le_succ p) ha)
    E (P.d n) poly raise n hz

theorem actual_cut_equiv (n : ℕ) :
    ∃ g : Quot I n ≃ₐ[k] Quot I n, ∃ u : (Quot I n)ˣ,
      (∀ p a, a ∈ (barIdeal I n)^p → g a-a ∈ (barIdeal I n)^(p+1)) ∧
      (u.val-1 ∈ barIdeal I n) ∧
      g (cut (k:=k) I n x) * u.val = cut (k:=k) I n y ∧
      (∀ a, g a = endAt (P.Dcut n) (P.timeBound n) a) ∧
      u.val = endAt (P.Lcut n) (P.timeBound n) 1 := by
  have bsmall : ∀ j, P.bcut n j ∈ barIdeal I n := fun j => Ideal.mem_map_of_mem _ (P.bsmall j)
  have h := contact_endpoint_canonical (barIdeal I n) n (P.d n) (P.M n) (cut_nil (I:=I) n)
    (P.Dcut n) (P.bcut n) (P.vcut n) (P.Dcut_derivation n) (P.Dcut_poly n)
    (P.bcut_poly n) (P.Dcut_raises n) bsmall (P.vcut_poly n) (P.ode_cut n)
  have ho : valueAtOne (P.vcut n) (P.M n) = cut (k:=k) I n x := P.one n
  have hz : P.vcut n 0 = cut (k:=k) I n y := congrArg (cut (k:=k) I n) P.zero
  rwa [ho,hz] at h

variable [IsAdicComplete I A]

set_option maxHeartbeats 1200000 in
include P in
theorem complete_contact :
    ∃ g : A ≃ₐ[k] A, ∃ u : Aˣ,
      (∀ p a, a ∈ I^p → g a-a ∈ I^(p+1)) ∧ (u.val-1 ∈ I) ∧ g x * u.val = y := by
  choose g u graise usmall eq eqg equ using (fun n : ℕ => actual_cut_equiv P n)
  let T : Tower (k:=k) I :=
    ⟨g, fun m n h a => by
      rw [eqg,eqg]
      exact endAt_natural (drop (k:=k) I h).toLinearMap (P.Dcut n) (P.Dcut m)
        (P.Dcut_natural h) (P.timeBound n) (P.timeBound m)
        (P.cut_bound n _ (P.Dcut_poly n) (P.Dcut_raises n))
        (P.cut_bound m _ (P.Dcut_poly m) (P.Dcut_raises m)) a⟩
  have U : CoherentUnits (k:=k) u := by
    intro m n h
    apply Units.ext
    change drop (k:=k) I h (u n).val = (u m).val
    rw [equ,equ]
    have z := endAt_natural (drop (k:=k) I h).toLinearMap (P.Lcut n) (P.Lcut m)
      (P.Lcut_natural h) (P.timeBound n) (P.timeBound m)
      (P.cut_bound n _ (P.Lcut_poly n) (P.Lcut_raises n))
      (P.cut_bound m _ (P.Lcut_poly m) (P.Lcut_raises m)) 1
    simpa using z
  refine ⟨T.assemble, liftUnits u U, ?_, ?_, compatible_contact T u U x y eq⟩
  · intro p a ha
    apply (Ideal.Quotient.eq_zero_iff_mem (I:=I^(p+1))).mp
    change cut (k:=k) I (p+1) (T.assemble a - a) = 0
    rw [map_sub, T.assemble_spec]
    have hh := graise (p+1) p (cut (k:=k) I (p+1) a) (cut_mem_barIdeal_pow I ha)
    rwa [barIdeal_pow_zero, Submodule.mem_bot] at hh
  · have hh := usmall 1
    have hz : barIdeal I 1 = ⊥ := by simpa using barIdeal_pow_zero I 1
    rw [hz, Submodule.mem_bot] at hh
    have h' : cut (k:=k) I 1 ((liftUnits u U).val - 1) = 0 := by
      rw [map_sub, cut_liftUnits, map_one]
      exact hh
    simpa only [pow_one] using (Ideal.Quotient.eq_zero_iff_mem.mp h')

#print axioms complete_contact
end HigherReconstruction.ContactFormal.Adic.Path
