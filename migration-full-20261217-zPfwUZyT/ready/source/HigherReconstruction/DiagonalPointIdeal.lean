import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.LocalRing.Basic
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
noncomputable section
namespace HigherReconstruction.PointRecovery.Corner
variable {R : Type*} [Ring R] {k : Type*} [Field k]

theorem words_kill (I : Ideal R) [I.IsTwoSided] (n : ℕ)
    (h : ∀ t : List R, (∀ a ∈ t, a ∈ I) → t.length = n → t.prod = 0) :
    I^n = ⊥ := by
  have aux : ∀ (m : ℕ) (x : R), x ∈ I^m → ∀ y : R,
      (∀ t : List R, (∀ a ∈ t, a ∈ I) → t.length = m → y*t.prod = 0) → y*x = 0 := by
    intro m
    induction m with
    | zero =>
      intro x _ y hy
      have e := hy [] (by simp) rfl
      rw [List.prod_nil,mul_one] at e
      rw [e,zero_mul]
    | succ m ih =>
      intro x hx y hy
      rw [Ideal.IsTwoSided.pow_succ] at hx
      refine Submodule.mul_induction_on (C:=fun z : R => y*z=0) hx ?_ ?_
      · intro a ha b hb
        change y*(a*b)=0
        rw [← mul_assoc]
        apply ih b hb
        intro t ht hlen
        rw [mul_assoc,← List.prod_cons]
        apply hy
        · intro u hu
          rcases List.mem_cons.mp hu with rfl|h
          · exact ha
          · exact ht u h
        · simp [hlen]
      · intro u v hu hv
        rw [mul_add,hu,hv,zero_add]
  apply bot_unique
  intro x hx
  have a := aux n x hx 1 (fun t ht hl => by rw [one_mul,h t ht hl])
  rw [one_mul] at a
  exact a

theorem local_from_kernel (f : R →+* k) (g : k →+* R)
    (hg : ∀ a, f (g a) = a) (hc : ∀ a x, Commute (g a) x)
    (hn : ∀ x, f x = 0 → IsNilpotent x) : IsLocalRing R := by
  have nt : Nontrivial R := ⟨0,1,fun e => zero_ne_one (α:=k) (by
    simpa only [map_zero,map_one] using congrArg f e)⟩
  have u (x : R) (hx : f x ≠ 0) : IsUnit x := by
    have v := ((isUnit_iff_ne_zero.mpr hx).map g)
    have z := hn (x-g (f x)) (by rw [map_sub,hg,sub_self])
    have e := z.isUnit_add_right_of_commute v (hc _ _).symm
    rwa [sub_add_cancel] at e
  apply IsLocalRing.of_isUnit_or_isUnit_one_sub_self
  intro x
  by_cases h : f x = 0
  · exact .inr (u _ (by rw [map_sub,map_one,h,sub_zero]; exact one_ne_zero))
  · exact .inl (u x h)

#print axioms words_kill
#print axioms local_from_kernel
end HigherReconstruction.PointRecovery.Corner
end
