import HigherReconstruction.FEMove
import Mathlib.RingTheory.Finiteness.Nakayama
import Mathlib.RingTheory.Jacobson.Radical

/-! # Moving a common depth witness through a finite direct decomposition -/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition.Periodic.Depth
open IsLocalRing
universe u
variable {R M N : Type u} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

theorem weak_retract (l : List R) (j : N →ₗ[R] M) (p : M →ₗ[R] N)
    (left : ∀ x, p (j x) = x) (h : Weak M l) : Weak N l := by
  induction l with
  | nil => trivial
  | cons x l ih =>
    refine ⟨ih h.1,fun y hy => ?_⟩
    have z := maps l j hy
    rw [map_smul] at z
    simpa only [left] using maps l p (h.2 _ z)

theorem weak_product (l : List R) (h : Weak M l) (g : Weak N l) : Weak (M × N) l := by
  induction l with
  | nil => trivial
  | cons x l ih =>
    refine ⟨ih h.1 g.1,fun y hy => ?_⟩
    have a := h.2 y.1 (maps l (LinearMap.fst R M N) hy)
    have b := g.2 y.2 (maps l (LinearMap.snd R M N) hy)
    have z := Submodule.add_mem (part l (M × N))
      (maps l (LinearMap.inl R M N) a) (maps l (LinearMap.inr R M N) b)
    simpa only [LinearMap.inl_apply,LinearMap.inr_apply,Prod.mk_add_mk,add_zero,
      zero_add,Prod.mk.eta] using z

variable [IsLocalRing R]
theorem ideal_le_closed (l : List R) (m : ∀ x ∈ l, x ∈ maximalIdeal R) :
    ideal l ≤ maximalIdeal R := by
  induction l with
  | nil => exact bot_le
  | cons x l ih =>
    refine sup_le (ih (fun y hy => m y (List.mem_cons_of_mem _ hy))) ?_
    exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (m x List.mem_cons_self))

theorem regular_of_weak [Module.Finite R M] [Nontrivial M]
    (l : List R) (m : ∀ x ∈ l, x ∈ maximalIdeal R) (h : Weak M l) :
    Regular M l := by
  refine ⟨h,?_⟩
  by_contra! e
  have z : (⊤ : Submodule R M) = ⊥ := by
    apply Module.Finite.fg_top.eq_bot_of_le_jacobson_smul
    have incl : ideal l ≤ Ideal.jacobson (⊥ : Ideal R) :=
      (ideal_le_closed l m).trans (maximalIdeal_le_jacobson ⊥)
    rw [Ideal.jacobson_bot] at incl
    apply le_trans (show (⊤ : Submodule R M) ≤ part l M from fun x _ => e x)
    exact Submodule.smul_le.mpr (fun _ ha _ ht => Submodule.smul_mem_smul (incl ha) ht)
  exact top_ne_bot z

#print axioms weak_retract
#print axioms weak_product
#print axioms regular_of_weak
end HigherReconstruction.FiniteQuotient.Recognition.Periodic.Depth
