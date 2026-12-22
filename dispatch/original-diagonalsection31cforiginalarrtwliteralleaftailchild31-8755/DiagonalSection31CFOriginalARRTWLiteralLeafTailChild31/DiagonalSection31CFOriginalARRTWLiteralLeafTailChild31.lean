import HigherReconstruction.DiagonalSection31CFOriginalARRTWLiteralLeafPathSplit31

/-! The first step of the same retained tail is its actual immediate
child (ARRTW §3.1). A singleton child is the terminal step, not an
artificial additional radial coordinate. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
variable {b n : ℕ}

theorem cf31ARRTWOriginalLeafTail_startsAtChild31
    (F : Finset (Finset (CFDoubleLabels31 b n))) (B C : Finset (CFDoubleLabels31 b n))
    (i : ↥B) (hC : C ∈ cf31ARRTWOriginalChildren31 F B) (hi : i.val ∈ C)
    (laminar : ∀ X ∈ F, ∀ Y ∈ F, X ⊆ Y ∨ Y ⊆ X ∨ Disjoint X Y) :
    ∃ l : List (Finset (CFDoubleLabels31 b n)),
      cf31ARRTWOriginalLeafTail31 F B i = C :: l ∧
      (1 < C.card ∨ l = []) := by
  classical
  let t := cf31ARRTWOriginalLeafTail31 F B i
  have hsort : t.Pairwise (fun D E => E ⊂ D) :=
    (cf31ARRTWOriginalLeafPath_order31 F i.val laminar).filter _
  obtain ⟨hCF,hCB,hmax⟩ := (cf31ARRTWOriginalChildren_mem31 F B C).mp hC
  have cm : C ∈ t := (cf31ARRTWOriginalLeafTail_mem31 F B i C).mpr ⟨⟨hCF,hi⟩,hCB⟩
  obtain ⟨l₀,l,e⟩ := List.append_of_mem cm
  have hnil : l₀ = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro D hD
    have dm : D ∈ t := by
      rw [e]
      exact List.mem_append_left _ hD
    obtain ⟨⟨hDF,_⟩,hDB⟩ := (cf31ARRTWOriginalLeafTail_mem31 F B i D).mp dm
    have hs := hsort
    rw [e] at hs
    have hCD : C ⊂ D := hs.rel_of_mem_append hD List.mem_cons_self
    exact hmax D hDF hCD hDB
  have e' : t = C :: l := by simpa only [hnil,List.nil_append] using e
  refine ⟨l,e',?_⟩
  by_cases hcard : 1 < C.card
  · exact Or.inl hcard
  · right
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro D hD
    have dm : D ∈ t := by
      rw [e']
      exact List.mem_cons_of_mem _ hD
    obtain ⟨⟨_,hiD⟩,_⟩ := (cf31ARRTWOriginalLeafTail_mem31 F B i D).mp dm
    have hs := hsort
    rw [e'] at hs
    have hDC : D ⊂ C := List.rel_of_pairwise_cons hs hD
    have hpos : 0 < D.card := Finset.card_pos.mpr ⟨i.val,hiD⟩
    have hlt : D.card < C.card := Finset.card_lt_card hDC
    exact hcard (by omega)

#print axioms cf31ARRTWOriginalLeafTail_startsAtChild31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
