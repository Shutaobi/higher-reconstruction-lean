import HigherReconstruction.HJCycle
import HigherReconstruction.HJSlice
import HigherReconstruction.HJOne
import HigherReconstruction.HJPerm

/-!
# Derive the permutation from ordinary decompositions, without a syzygy input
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



variable (u : Unique R A) (C : ∀ i, Cycle R (A i))

include u C in
theorem square (κ : V → List V) (d : ∀ i, Form R A (C i).B (κ i)) :
    ∀ i, ((κ i).flatMap κ).Perm [i] := by
  have w (i : V) : First R A (A i) (κ i) :=
    ⟨(C i).B,Fin (C i).n → R,inferInstance,inferInstance,inferInstance,inferInstance,
      inferInstance,inferInstance,⟨(C i).p⟩,d i⟩
  intro i
  have v : First R A (C i).B [i] :=
    ⟨A i,Fin (C i).m → R,inferInstance,inferInstance,inferInstance,inferInstance,
      inferInstance,inferInstance,⟨(C i).q⟩,Form.term i⟩
  exact First.unique u (apply_first κ w (d i)) v

include u C in
theorem substitute (h : ∀ i, ∃ l, Form R A (C i).B l) :
    ∃ σ : Equiv.Perm V, Function.Involutive σ ∧
      (∀ i, Form R A (C i).B [σ i]) ∧
      ∀ i, Nonempty (StablePair R (A (σ i)) (C i).B) := by
  choose κ d using h
  obtain ⟨σ,inv,e⟩ := permutation κ (square u C κ d)
  refine ⟨σ,inv,fun i => e i ▸ d i,fun i => ?_⟩
  obtain ⟨z⟩ := one_pair (d i) (e i)
  exact ⟨z.symm⟩

#print axioms square
#print axioms substitute

end HigherReconstruction.D5Contact.Formal.Geometry.Fibre.McKay

