import HigherReconstruction.HJFinite

/-!
# The empty list detects finite free modules in an explicit decomposition
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Fibre.McKay
open FiniteQuotient FiniteQuotient.Recognition.Periodic
universe u
variable {R M N L P Q : Type u} [CommRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup L] [Module R L] [AddCommGroup P] [Module R P]
  [AddCommGroup Q] [Module R Q]
variable {V : Type} {A : V → Type u} [∀ i, AddCommGroup (A i)] [∀ i, Module R (A i)]
set_option maxHeartbeats 1400000
attribute [local instance] finite_pair



theorem empty_free {l : List V} (d : Form R A M l) (h : l=[]) :
    Module.Free R M ∧ Module.Finite R M := by
  induction d with
  | free M => exact ⟨inferInstance,inferInstance⟩
  | term i => cases h
  | prod _ _ a b =>
    obtain ⟨hl,hr⟩ := List.append_eq_nil_iff.mp h
    obtain ⟨_,_⟩ := a hl
    obtain ⟨_,_⟩ := b hr
    exact ⟨inferInstance,inferInstance⟩
  | via e _ a =>
    obtain ⟨_,_⟩ := a h
    exact ⟨Module.Free.of_equiv e,Module.Finite.of_surjective e.toLinearMap e.surjective⟩

def dropFree (R M N : Type u) [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [Module.Free R N] [Module.Finite R N] :
    StablePair R (M × N) M where
  a := LinearMap.fst R M N
  b := LinearMap.inl R M N
  ba := by
    refine ⟨N,inferInstance,inferInstance,inferInstance,inferInstance,
      LinearMap.snd R M N,-LinearMap.inr R M N,fun x => ?_⟩
    apply Prod.ext <;> simp
  ab := by
    have e : (LinearMap.fst R M N).comp (LinearMap.inl R M N) = LinearMap.id := rfl
    rw [e,sub_self]
    exact (through_iff _).mp Through.zero

theorem append_one {l r : List V} {i : V} (h : l++r=[i]) :
    (l=[] ∧ r=[i]) ∨ (l=[i] ∧ r=[]) := by
  cases l with
  | nil => exact Or.inl ⟨rfl,h⟩
  | cons j l =>
    rw [List.cons_append,List.cons.injEq,List.append_eq_nil_iff] at h
    exact Or.inr ⟨by rw [h.1,h.2.1],h.2.2⟩

#print axioms empty_free
#print axioms dropFree
#print axioms append_one

end HigherReconstruction.D5Contact.Formal.Geometry.Fibre.McKay

