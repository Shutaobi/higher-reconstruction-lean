import HigherReconstruction.HJList

/-!
# A nonnegative substitution whose square fixes every letter is an involution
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



variable (κ : V → List V) (h : ∀ i, ((κ i).flatMap κ).Perm [i])

include h

theorem nonempty (i : V) : κ i ≠ [] := by
  intro e
  have q := (h i).length_eq
  simp [e] at q

theorem grows (l : List V) : l.length ≤ (l.flatMap κ).length := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons i l ih =>
    rw [List.length_cons,List.flatMap_cons,List.length_append]
    have p := List.length_pos_iff.mpr (nonempty κ h i)
    omega

theorem single (i : V) : ∃ j, κ i = [j] := by
  have a := grows κ h (κ i)
  rw [(h i).length_eq] at a
  have b := List.length_pos_iff.mpr (nonempty κ h i)
  exact List.length_eq_one_iff.mp (by simp only [List.length_cons,List.length_nil] at a;omega)

theorem permutation : ∃ σ : Equiv.Perm V, Function.Involutive σ ∧ ∀ i, κ i = [σ i] := by
  choose f hf using single κ h
  have d (i : V) : f (f i) = i := by
    have hl := h i
    rw [hf i,List.flatMap_cons,List.flatMap_nil,List.append_nil,hf] at hl
    exact List.singleton_perm_singleton.mp hl
  exact ⟨⟨f,f,d,d⟩,d,hf⟩

#print axioms single
#print axioms permutation

end HigherReconstruction.D5Contact.Formal.Geometry.Fibre.McKay

