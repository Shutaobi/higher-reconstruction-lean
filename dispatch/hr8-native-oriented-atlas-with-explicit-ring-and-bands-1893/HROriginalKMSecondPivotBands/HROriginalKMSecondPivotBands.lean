import D5GeoKMOriginalResidualAmbientTriple

/-!
The actual pair slot interval is symmetric in the chart labels once
regarded as a set of original projective slots. The same three charts
therefore have one actual union slot set, in any cyclic presentation.
This is the finite indexing lemma for native `Scheme.GlueData`.
-/

namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient.HROriginalSecondPivotBands

def slotBand (r s : Fin 5) : Finset (Fin 4) :=
  changingSlots (min r s) (max r s)

theorem slotBand_of_le (r s : Fin 5) (h : r ≤ s) : slotBand r s = changingSlots r s := by
  simp only [slotBand, min_eq_left h, max_eq_right h]

theorem slotBand_symm (r s : Fin 5) : slotBand r s = slotBand s r := by
  simp only [slotBand, min_comm r s, max_comm r s]

theorem slotBand_iff (r s : Fin 5) (j : Fin 4) :
    j ∈ slotBand r s ↔
      (j.castSucc < r ∧ ¬ j.castSucc < s) ∨ (j.castSucc < s ∧ ¬ j.castSucc < r) := by
  by_cases hrs : r ≤ s
  · rw [slotBand_of_le r s hrs, mem_changingSlots]
    constructor
    · rintro ⟨h₁, h₂⟩
      exact Or.inr ⟨h₂, not_lt_of_ge h₁⟩
    · rintro (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩)
      · exact (h₂ (lt_of_lt_of_le h₁ hrs)).elim
      · exact ⟨le_of_not_gt h₂, h₁⟩
  · have hsr : s ≤ r := le_of_not_ge hrs
    rw [slotBand_symm r s, slotBand_of_le s r hsr, mem_changingSlots]
    constructor
    · rintro ⟨h₁, h₂⟩
      exact Or.inl ⟨h₂, not_lt_of_ge h₁⟩
    · rintro (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩)
      · exact ⟨le_of_not_gt h₂, h₁⟩
      · exact (h₂ (lt_of_lt_of_le h₁ hsr)).elim

theorem slotBand_self (r : Fin 5) : slotBand r r = ∅ := by
  ext j
  simp only [slotBand_iff, and_not_self, or_self, Finset.notMem_empty]

def tripleBand (r s t : Fin 5) : Finset (Fin 4) := slotBand r s ∪ slotBand r t

theorem tripleBand_cycle (r s t : Fin 5) : tripleBand r s t = tripleBand s t r := by
  ext j
  simp only [tripleBand, Finset.mem_union, slotBand_iff]
  by_cases hr : j.castSucc < r <;> by_cases hs : j.castSucc < s <;> by_cases ht : j.castSucc < t <;>
    simp [hr, hs, ht]

theorem tripleBand_ordered (r s t : Fin 5) (hrs : r ≤ s) (hst : s ≤ t) :
    tripleBand r s t = changingSlots r t := by
  simp only [tripleBand, slotBand_of_le _ _ hrs, slotBand_of_le _ _ (hrs.trans hst)]
  rw [← changingSlots_append r s t hrs hst]
  exact Finset.union_eq_right.mpr Finset.subset_union_left

#print axioms slotBand_iff
#print axioms slotBand_self
#print axioms tripleBand_cycle
#print axioms tripleBand_ordered

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient.HROriginalSecondPivotBands
