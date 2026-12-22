import HigherReconstruction.DiagonalSection31CFOriginalARRTWLiteralLeafPath31

/-! Exact split of a published nested leaf chain through its retained
parent. The prefix lists all ancestors of that very parent (including
itself) and is independent of the retained labelled leaf used to read
it. The tail lists the descendants through the given leaf only. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

variable {b n : ℕ}

def cf31ARRTWOriginalCommonPrefix31
    (F : Finset (Finset (CFDoubleLabels31 b n))) (B : Finset (CFDoubleLabels31 b n))
    (i : ↥B) : List (Finset (CFDoubleLabels31 b n)) := by
  classical
  exact (cf31ARRTWOriginalLeafPath31 F i.val).filter (fun C => decide (B ⊆ C))

def cf31ARRTWOriginalLeafTail31
    (F : Finset (Finset (CFDoubleLabels31 b n))) (B : Finset (CFDoubleLabels31 b n))
    (i : ↥B) : List (Finset (CFDoubleLabels31 b n)) := by
  classical
  exact (cf31ARRTWOriginalLeafPath31 F i.val).filter (fun C => decide (C ⊂ B))

theorem cf31ARRTWOriginalCommonPrefix_mem31
    (F : Finset (Finset (CFDoubleLabels31 b n))) (B : Finset (CFDoubleLabels31 b n))
    (i : ↥B) (C : Finset (CFDoubleLabels31 b n)) :
    C ∈ cf31ARRTWOriginalCommonPrefix31 F B i ↔ C ∈ F ∧ B ⊆ C := by
  classical
  simp only [cf31ARRTWOriginalCommonPrefix31, List.mem_filter,
    cf31ARRTWOriginalLeafPath_mem31, decide_eq_true_eq]
  exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1,h.2 i.property⟩,h.2⟩⟩

theorem cf31ARRTWOriginalLeafTail_mem31
    (F : Finset (Finset (CFDoubleLabels31 b n))) (B : Finset (CFDoubleLabels31 b n))
    (i : ↥B) (C : Finset (CFDoubleLabels31 b n)) :
    C ∈ cf31ARRTWOriginalLeafTail31 F B i ↔ (C ∈ F ∧ i.val ∈ C) ∧ C ⊂ B := by
  classical
  simp only [cf31ARRTWOriginalLeafTail31, List.mem_filter,
    cf31ARRTWOriginalLeafPath_mem31, decide_eq_true_eq]

/-- The common path is chosen from a single actual labelled leaf.
For all leaves of the node, including the ones retained in a proper
subset, this is an exact prefix in the actual rooted tree. -/
theorem cf31ARRTWOriginalLeafPath_split31
    (F : Finset (Finset (CFDoubleLabels31 b n))) (B : Finset (CFDoubleLabels31 b n))
    (hB : B ∈ F) (i₀ i : ↥B)
    (laminar : ∀ X ∈ F, ∀ Y ∈ F, X ⊆ Y ∨ Y ⊆ X ∨ Disjoint X Y) :
    cf31ARRTWOriginalLeafPath31 F i.val =
      cf31ARRTWOriginalCommonPrefix31 F B i₀ ++ cf31ARRTWOriginalLeafTail31 F B i := by
  classical
  let r : Finset (CFDoubleLabels31 b n) → Finset (CFDoubleLabels31 b n) → Prop :=
    fun C D => D ⊂ C
  have hp : (cf31ARRTWOriginalCommonPrefix31 F B i₀).Pairwise r :=
    (cf31ARRTWOriginalLeafPath_order31 F i₀.val laminar).filter _
  have ht : (cf31ARRTWOriginalLeafTail31 F B i).Pairwise r :=
    (cf31ARRTWOriginalLeafPath_order31 F i.val laminar).filter _
  have hh : (cf31ARRTWOriginalCommonPrefix31 F B i₀ ++
      cf31ARRTWOriginalLeafTail31 F B i).Sorted (fun C D => D ⊂ C) := by
    change (cf31ARRTWOriginalCommonPrefix31 F B i₀ ++
      cf31ARRTWOriginalLeafTail31 F B i).Pairwise r
    refine List.pairwise_append.mpr ⟨hp,ht,?_⟩
    intro C hC D hD
    have e : B ⊆ C := ((cf31ARRTWOriginalCommonPrefix_mem31 F B i₀ C).mp hC).2
    have h : D ⊂ B := ((cf31ARRTWOriginalLeafTail_mem31 F B i D).mp hD).2
    exact Finset.ssubset_def.mpr ⟨(Finset.ssubset_def.mp h).1.trans e,
      fun k => (Finset.ssubset_def.mp h).2 (e.trans k)⟩
  letI : IsIrrefl (Finset (CFDoubleLabels31 b n)) (fun C D => D ⊂ C) :=
    ⟨fun C => lt_irrefl C⟩
  letI : IsAntisymm (Finset (CFDoubleLabels31 b n)) (fun C D => D ⊂ C) :=
    ⟨fun _ _ e f => False.elim ((Finset.ssubset_def.mp e).2 (Finset.ssubset_def.mp f).1)⟩
  apply List.Sorted.eq_of_mem_iff (cf31ARRTWOriginalLeafPath_order31 F i.val laminar) hh
  intro C
  rw [List.mem_append, cf31ARRTWOriginalLeafPath_mem31,
    cf31ARRTWOriginalCommonPrefix_mem31, cf31ARRTWOriginalLeafTail_mem31]
  constructor
  · intro h
    by_cases hBC : B ⊆ C
    · exact Or.inl ⟨h.1,hBC⟩
    · rcases laminar C h.1 B hB with e | e | e
      · exact Or.inr ⟨h, Finset.ssubset_def.mpr ⟨e,hBC⟩⟩
      · exact False.elim (hBC e)
      · exact False.elim ((Finset.disjoint_left.mp e) h.2 i.property)
  · rintro (h | h)
    · exact ⟨h.1,h.2 i.property⟩
    · exact h.1

#print axioms cf31ARRTWOriginalCommonPrefix_mem31
#print axioms cf31ARRTWOriginalLeafTail_mem31
#print axioms cf31ARRTWOriginalLeafPath_split31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
