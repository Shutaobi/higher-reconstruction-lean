import HigherReconstruction.ContactBarLogAssemble
/-! Local polynomial interpolation in arbitrary dimension.
No uniform bound in the vector is needed. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.BarLog.Middle
open Polynomial
open scoped TensorProduct
variable {k V Z : Type*} [Field k] [AddCommGroup V] [Module k V]
  [AddCommGroup Z] [Module k Z]
set_option maxHeartbeats 1200000


inductive Curve : (k → V) → Prop
  | const (v : V) : Curve (fun _ => v)
  | add {f g : k → V} : Curve f → Curve g → Curve (fun t => f t + g t)
  | times (p : k[X]) {f : k → V} : Curve f → Curve (fun t => p.eval t • f t)

variable {f g : k → V}

theorem Curve.map (h : Curve f) (u : V →ₗ[k] Z) : Curve (fun t => u (f t)) := by
  induction h with
  | const v => exact .const _
  | add _ _ a b => simpa only [map_add] using a.add b
  | times p _ a => simpa only [map_smul] using Curve.times p a

theorem Curve.run {F : k → V →ₗ[k] Z} (h : Curve f) (hf : ∀ x, Curve (fun t => F t x)) :
    Curve (fun t => F t (f t)) := by
  induction h with
  | const v => exact hf v
  | add _ _ a b => simpa only [map_add] using a.add b
  | times p _ a => simpa only [map_smul] using Curve.times p a

theorem Curve.clock (h : Curve f) (q : k[X]) : Curve (fun t => f (q.eval t)) := by
  induction h with
  | const => exact .const _
  | add _ _ a b => exact a.add b
  | times p _ a => simpa only [Polynomial.eval_comp] using Curve.times (p.comp q) a

theorem Curve.paired (h : Curve f) (l : Curve g) :
    Curve (fun t => f t ⊗ₜ[k] g t) := by
  apply h.run (F:=fun t => (TensorProduct.mk k V V).flip (g t))
  intro x
  exact l.map (TensorProduct.mk k V V x)

theorem Curve.sum {ι : Type*} (S : Finset ι) (u : ι → k → V)
    (h : ∀ i, Curve (u i)) : Curve (fun t => ∑ i ∈ S, u i t) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (Curve.const (k:=k) (0 : V))
  | @insert i s hi ih => simpa only [Finset.sum_insert hi] using (h i).add ih

theorem Curve.probe (h : Curve f) (l : V →ₗ[k] k) :
    ∃ p : k[X], ∀ t, p.eval t = l (f t) := by
  induction h with
  | const v => exact ⟨C (l v), fun t => eval_C⟩
  | add _ _ a b =>
    obtain ⟨p,hp⟩ := a
    obtain ⟨q,hq⟩ := b
    exact ⟨p+q,fun t => by rw [eval_add,hp,hq,map_add]⟩
  | times p _ a =>
    obtain ⟨q,hq⟩ := a
    exact ⟨p*q,fun t => by rw [eval_mul,hq,map_smul,smul_eq_mul]⟩

variable [CharZero k]

theorem Curve.ext (h : Curve f) (l : Curve g) (a : ∀ m : ℕ, f m = g m) :
    ∀ t, f t = g t := by
  intro t
  let b := Module.Free.chooseBasis k V
  apply b.repr.injective
  apply Finsupp.ext
  intro i
  let w : V →ₗ[k] k := (Finsupp.lapply i).comp b.repr.toLinearMap
  obtain ⟨p,hp⟩ := h.probe w
  obtain ⟨q,hq⟩ := l.probe w
  have he : p = q := by
    apply sub_eq_zero.mp
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply (Set.infinite_range_of_injective (Nat.cast_injective (R:=k))).mono
    rintro z ⟨m,rfl⟩
    rw [Set.mem_setOf_eq, Polynomial.IsRoot.def, eval_sub,hp,hq,a,sub_self]
  change w (f t) = w (g t)
  rw [← hp,← hq,he]

theorem Curve.subspace (h : Curve f) (S : Submodule k V)
    (a : ∀ m : ℕ, f m ∈ S) : ∀ t, f t ∈ S := by
  intro t
  apply (Submodule.Quotient.mk_eq_zero S).mp
  exact (h.map S.mkQ).ext (.const 0)
    (fun m => (Submodule.Quotient.mk_eq_zero S).mpr (a m)) t

#print axioms Curve.run
#print axioms Curve.paired
#print axioms Curve.ext
#print axioms Curve.subspace
end HigherReconstruction.ContactFormal.BarLog.Middle
end
