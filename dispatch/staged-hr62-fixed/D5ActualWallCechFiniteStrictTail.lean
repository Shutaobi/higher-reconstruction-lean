import Mathlib.Data.Fintype.Card

/-! A strictly increasing Čech atlas of N charts has no degree q
slot for q ≥ N. This does not assert that mere simplicial
normalization of unrestricted index tuples is bounded. -/
namespace HigherReconstruction.D5ActualWallFlatCech

abbrev ActualStrictCechSlot (N q : ℕ) := {a : Fin (q+1) → Fin N // StrictMono a}

theorem actualStrictCech_slots_empty (N q : ℕ) (h : N ≤ q) :
    IsEmpty (ActualStrictCechSlot N q) := by
  refine ⟨fun ⟨a, ha⟩ => ?_⟩
  have hab := Fintype.card_le_of_injective a ha.injective
  simp only [Fintype.card_fin] at hab
  omega

theorem actualStrictCech_tail_subsingleton (N q : ℕ) (h : N ≤ q)
    (P : ActualStrictCechSlot N q → Type*) : Subsingleton (∀ a, P a) := by
  letI := actualStrictCech_slots_empty N q h
  exact ⟨fun a b => funext (fun i => isEmptyElim i)⟩

#print axioms actualStrictCech_slots_empty
#print axioms actualStrictCech_tail_subsingleton
end HigherReconstruction.D5ActualWallFlatCech
