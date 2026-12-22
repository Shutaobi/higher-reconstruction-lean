import HigherReconstruction.DiagonalSection31CFOriginalARRTWLiteralLeafTailChild31

/-! Exact one-step suffix equality for the same original nested
leaf path. The tail inside a native parent is its actual maximal
child followed by the tail inside that very child, in the
literal original decreasing inclusion order. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

variable {b n : ℕ}

theorem cf31ARRTWOriginalLeafTail_consChild31
    (F : Finset (Finset (CFDoubleLabels31 b n))) (B C : Finset (CFDoubleLabels31 b n))
    (i : ↥B) (hC : C ∈ cf31ARRTWOriginalChildren31 F B) (hi : i.val ∈ C)
    (laminar : ∀ X ∈ F, ∀ Y ∈ F, X ⊆ Y ∨ Y ⊆ X ∨ Disjoint X Y) :
    cf31ARRTWOriginalLeafTail31 F B i =
      C :: cf31ARRTWOriginalLeafTail31 F C ⟨i.val,hi⟩ := by
  classical
  let r : Finset (CFDoubleLabels31 b n) → Finset (CFDoubleLabels31 b n) → Prop :=
    fun X Y => Y ⊂ X
  obtain ⟨l,e,_⟩ := cf31ARRTWOriginalLeafTail_startsAtChild31 F B C i hC hi laminar
  let L := cf31ARRTWOriginalLeafTail31 F C ⟨i.val,hi⟩
  have hCB : C ⊂ B := ((cf31ARRTWOriginalChildren_mem31 F B C).mp hC).2.1
  have hsort : (C :: l).Pairwise r := by
    rw [← e]
    exact (cf31ARRTWOriginalLeafPath_order31 F i.val laminar).filter _
  have hL : L.Sorted r := (cf31ARRTWOriginalLeafPath_order31 F i.val laminar).filter _
  letI : IsIrrefl (Finset (CFDoubleLabels31 b n)) r := ⟨fun X => lt_irrefl X⟩
  letI : IsAntisymm (Finset (CFDoubleLabels31 b n)) r :=
    ⟨fun _ _ h k => False.elim ((Finset.ssubset_def.mp h).2 (Finset.ssubset_def.mp k).1)⟩
  suffices h : l = L from e.trans (congrArg (List.cons C) h)
  apply List.Sorted.eq_of_mem_iff hsort.of_cons hL
  intro D
  constructor
  · intro hd
    have hm : D ∈ cf31ARRTWOriginalLeafTail31 F B i :=
      e.symm ▸ List.mem_cons_of_mem C hd
    exact (cf31ARRTWOriginalLeafTail_mem31 F C ⟨i.val,hi⟩ D).mpr
      ⟨((cf31ARRTWOriginalLeafTail_mem31 F B i D).mp hm).1,List.rel_of_pairwise_cons hsort hd⟩
  · intro hd
    obtain ⟨hF,hDC⟩ := (cf31ARRTWOriginalLeafTail_mem31 F C ⟨i.val,hi⟩ D).mp hd
    have h₁ := Finset.ssubset_def.mp hDC
    have h₂ := Finset.ssubset_def.mp hCB
    have hDB : D ⊂ B := Finset.ssubset_def.mpr
      ⟨fun _ hx => h₂.1 (h₁.1 hx),fun hBD => h₂.2 (fun _ hx => h₁.1 (hBD hx))⟩
    have hm : D ∈ cf31ARRTWOriginalLeafTail31 F B i :=
      (cf31ARRTWOriginalLeafTail_mem31 F B i D).mpr ⟨hF,hDB⟩
    exact (List.mem_cons.mp (e ▸ hm)).resolve_left (ssubset_iff_subset_ne.mp hDC).2

#print axioms cf31ARRTWOriginalLeafTail_consChild31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
