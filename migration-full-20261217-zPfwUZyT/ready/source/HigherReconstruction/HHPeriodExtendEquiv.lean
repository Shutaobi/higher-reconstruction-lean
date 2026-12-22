import HigherReconstruction.HHPeriodDGPair

/-!
# Completing an equivalence of the Verdier quotients

Both completions may contain new objects. We use the summand
description separately in each variable to prove full faithfulness,
then split a lifted idempotent. No generator in either quotient and
no equivalence axiom for the extended functor are required.
-/
noncomputable section
namespace HigherReconstruction.Periodic

universe u v w z

namespace Cat
variable {O : Type v} {U : Type w} {C V : Cat.{u} O} {D W : Cat.{u} U}
  {f : O → U} {F : Functor C D f} {q : Functor C V id} {r : Functor D W id}
  {J : Functor V W f} {X Y Z : O} {T : U} {i : ℤ}

variable {I N : Type v} {K : Cat.{u} I} {P : Cat.{u} N}
  {j : O → I} {ι : Functor V K j} {n : U → N} {τ : Functor W P n}
  {g : I → N} {H : Functor K P g}

theorem Completion.dense (h : Completion ι) : Functor.Dense K j := by
  intro B t b Y
  obtain ⟨X,a,z,ha,hz,e⟩ := h.summands Y
  exact t.split ha (by simpa using hz) e (b X)

namespace Extends
variable (e : Extends ι (J.follow τ) H) (k : Completion ι) (l : Completion τ)
include e k l

theorem completion_ff (h : J.FullyFaithful) : H.FullyFaithful := by
  have u : (J.follow τ).FullyFaithful :=
    fun X Y i => J.follow_bijective τ (h X Y i) (l.ff _ _ i)
  have b (X : O) : ∀ B, H.Comparison true (j X) B :=
    k.dense _ (H.target_thick true (j X))
      (fun Y => Range.everywhere.mpr (e.on_embedded k u X Y))
  intro A B
  exact Range.everywhere.mp (k.dense _ (H.source_thick true B) (fun X => b X B) A)

theorem completion_equiv (h : J.Equivalence) : H.Equivalence := by
  have ff := e.completion_ff k l h.1
  refine ⟨ff,?_⟩
  intro T
  obtain ⟨Y,a,b,ha,hb,e₀⟩ := l.summands T
  obtain ⟨X,⟨c⟩⟩ := h.2 Y
  let p := (e.iso X).comp (τ.iso c) (show (0:ℤ)+0=0 by omega)
  apply ff.summand k.complete (P.mul_mem' ha p.cog (by omega)) (P.mul_mem' p.grade hb (by omega))
  rw [P.assoc,← P.assoc p.inv,p.right,P.one_mul,e₀]

end Extends
end Cat

end HigherReconstruction.Periodic
