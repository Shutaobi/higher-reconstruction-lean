import HigherReconstruction.D5GeoCechRestrictions

/-! Degree-zero Čech cycles give equality, not only the vanishing
of the sum of signs. A two-index slot has coefficients +1 and -1. -/
noncomputable section

namespace HigherReconstruction.D5Contact.Formal.Geometry.Cech
open scoped BigOperators
universe u
variable {m : ℕ}
variable {B : Type u} [CommRing B]
variable {E : Finset (Fin m) → Type u} [∀ s, AddCommGroup (E s)] [∀ s, Module B (E s)]

theorem twoFaceZsmul_sum_zero_iff (s : Intersection m 1) (g : Face s.val → E s.val) :
    (∑ i : Face s.val, sign s.val i.val • g i) = 0 ↔ ∀ i j, g i = g j := by
  classical
  rcases s with ⟨s, hs⟩
  obtain ⟨a, b, hne, rfl⟩ := Finset.card_eq_two.mp (show s.card = 2 from hs)
  let a' : Face ({a,b} : Finset (Fin m)) := ⟨a, by simp⟩
  let b' : Face ({a,b} : Finset (Fin m)) := ⟨b, by simp⟩
  have hab : a' ≠ b' := fun h => hne (congrArg Subtype.val h)
  have covers (i : Face ({a,b} : Finset (Fin m))) : i = a' ∨ i = b' := by
    rcases Finset.mem_insert.mp i.property with h | h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Subtype.ext (Finset.mem_singleton.mp h))
  have all : (Finset.univ : Finset (Face ({a,b} : Finset (Fin m)))) = {a',b'} := by
    ext i
    constructor
    · intro _
      rcases covers i with h | h
      · exact Finset.mem_insert.mpr (Or.inl h)
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr h))
    · intro _
      exact Finset.mem_univ i
  change (∑ i : Face ({a,b} : Finset (Fin m)), sign ({a,b} : Finset (Fin m)) i.val • g i) = 0 ↔ _
  rw [all, Finset.sum_pair hab]
  have equal : (sign ({a,b} : Finset (Fin m)) a'.val • g a' +
      sign ({a,b} : Finset (Fin m)) b'.val • g b' = 0) ↔ g a' = g b' := by
    rcases lt_or_gt_of_ne hne with e | e
    · have en : ¬ b < a := not_lt.mpr e.le
      have sa : sign ({a,b} : Finset (Fin m)) a'.val = 1 := by
        simp [a', sign, Finset.filter_insert, Finset.filter_singleton, en]
      have sb : sign ({a,b} : Finset (Fin m)) b'.val = -1 := by
        simp [b', sign, Finset.filter_insert, Finset.filter_singleton, e]
      rw [sa, sb, one_zsmul, neg_one_zsmul, ← sub_eq_add_neg, sub_eq_zero]
    · have en : ¬ a < b := not_lt.mpr e.le
      have sa : sign ({a,b} : Finset (Fin m)) a'.val = -1 := by
        simp [a', sign, Finset.filter_insert, Finset.filter_singleton, e]
      have sb : sign ({a,b} : Finset (Fin m)) b'.val = 1 := by
        simp [b', sign, Finset.filter_insert, Finset.filter_singleton, en]
      rw [sa, sb, one_zsmul, neg_one_zsmul]
      have swap : -g a' + g b' = g b' - g a' :=
        (add_comm (-g a') (g b')).trans (sub_eq_add_neg (g b') (g a')).symm
      rw [swap, sub_eq_zero]
      exact ⟨Eq.symm, Eq.symm⟩
  rw [equal]
  refine ⟨fun h i j => ?_, fun h => h a' b'⟩
  rcases covers i with hi | hi <;> rcases covers j with hj | hj
  · exact (congrArg g hi).trans (congrArg g hj).symm
  · exact (congrArg g hi).trans (h.trans (congrArg g hj).symm)
  · exact (congrArg g hi).trans (h.symm.trans (congrArg g hj).symm)
  · exact (congrArg g hi).trans (congrArg g hj).symm

theorem deltaZero_iff_equalActualFaces (r : Restrictions (B:=B) E) (g : Slots E 0) :
    delta r 0 g = 0 ↔ ∀ (s : Intersection m 1) (i j : Face s.val),
      r s.val i (g (face s i)) = r s.val j (g (face s j)) := by
  constructor
  · intro h s
    apply (twoFaceZsmul_sum_zero_iff s (fun i => r s.val i (g (face s i)))).mp
    exact congrArg (fun x : Slots E 1 => x s) h
  · intro h
    funext s
    exact (twoFaceZsmul_sum_zero_iff s (fun i => r s.val i (g (face s i)))).mpr (h s)

#print axioms twoFaceZsmul_sum_zero_iff
#print axioms deltaZero_iff_equalActualFaces
end HigherReconstruction.D5Contact.Formal.Geometry.Cech
end
