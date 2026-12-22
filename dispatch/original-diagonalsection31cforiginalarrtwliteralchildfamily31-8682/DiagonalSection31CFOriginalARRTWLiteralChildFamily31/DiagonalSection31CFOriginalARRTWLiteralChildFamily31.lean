import HigherReconstruction.DiagonalSection31CFOriginalARRTWRetainedLeastAncestor31

/-! The children used here are exactly the maximal proper members
of the original finite nested family, including its singleton leaves,
as in ARRTW §3.1. Coverage, disjointness and the properness tests
needed for the original chart's root/tail reads are consequences of
that family. No separately chosen partition of doubled labels. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
variable {b n : ℕ}

def cf31ARRTWOriginalChildren31
    (F : Finset (Finset (CFDoubleLabels31 b n))) (B : Finset (CFDoubleLabels31 b n)) :
    Finset (Finset (CFDoubleLabels31 b n)) := by
  classical
  exact F.filter (fun C => C ⊂ B ∧ ∀ D ∈ F, C ⊂ D → ¬ D ⊂ B)

theorem cf31ARRTWOriginalChildren_mem31
    (F : Finset (Finset (CFDoubleLabels31 b n))) (B C : Finset (CFDoubleLabels31 b n)) :
    C ∈ cf31ARRTWOriginalChildren31 F B ↔
      C ∈ F ∧ C ⊂ B ∧ ∀ D ∈ F, C ⊂ D → ¬ D ⊂ B := by
  classical
  unfold cf31ARRTWOriginalChildren31
  exact Finset.mem_filter

/-- Every original leaf inside a genuine nonsingleton cluster lies
in one of its maximal proper subclusters. -/
theorem cf31ARRTWOriginalChildren_cover31
    (F : Finset (Finset (CFDoubleLabels31 b n)))
    (singletons : ∀ i : CFDoubleLabels31 b n, {i} ∈ F)
    (B : Finset (CFDoubleLabels31 b n)) (hB : 1 < B.card) :
    ∀ i ∈ B, ∃ C ∈ cf31ARRTWOriginalChildren31 F B, i ∈ C := by
  classical
  intro i hi
  let Q (m : ℕ) := ∃ C : Finset (CFDoubleLabels31 b n),
    C ∈ F ∧ C ⊂ B ∧ i ∈ C ∧ B.card - C.card = m
  have his : ({i} : Finset (CFDoubleLabels31 b n)) ⊂ B := by
    apply ssubset_iff_subset_ne.mpr
    refine ⟨Finset.singleton_subset_iff.mpr hi,?_⟩
    intro e
    rw [← e,Finset.card_singleton] at hB
    exact lt_irrefl _ hB
  have hex : ∃ m, Q m :=
    ⟨_,{i},singletons i,his,Finset.mem_singleton_self _,rfl⟩
  obtain ⟨C,hCF,hCB,hiC,hC⟩ := Nat.find_spec hex
  refine ⟨C,(cf31ARRTWOriginalChildren_mem31 F B C).mpr ⟨hCF,hCB,?_⟩,hiC⟩
  intro D hDF hCD hDB
  have m : Nat.find hex ≤ B.card - D.card := Nat.find_min' hex
    ⟨D,hDF,hDB,(ssubset_iff_subset_ne.mp hCD).1 hiC,rfl⟩
  have l := Finset.card_lt_card hCD
  have u := Finset.card_lt_card hDB
  omega

theorem cf31ARRTWOriginalChildren_disjoint31
    (F : Finset (Finset (CFDoubleLabels31 b n))) (B : Finset (CFDoubleLabels31 b n))
    (laminar : ∀ X ∈ F, ∀ Y ∈ F, X ⊆ Y ∨ Y ⊆ X ∨ Disjoint X Y)
    (C D : Finset (CFDoubleLabels31 b n))
    (hC : C ∈ cf31ARRTWOriginalChildren31 F B)
    (hD : D ∈ cf31ARRTWOriginalChildren31 F B) (h : C ≠ D) : Disjoint C D := by
  have c := (cf31ARRTWOriginalChildren_mem31 F B C).mp hC
  have d := (cf31ARRTWOriginalChildren_mem31 F B D).mp hD
  rcases laminar C c.1 D d.1 with e | e | e
  · exact False.elim (c.2.2 D d.1 (ssubset_iff_subset_ne.mpr ⟨e,h⟩) d.2.1)
  · exact False.elim (d.2.2 C c.1 (ssubset_iff_subset_ne.mpr ⟨e,Ne.symm h⟩) c.2.1)
  · exact e

theorem cf31ARRTWOriginalChildren_proper31
    (F : Finset (Finset (CFDoubleLabels31 b n))) (B C : Finset (CFDoubleLabels31 b n))
    (hC : C ∈ cf31ARRTWOriginalChildren31 F B) :
    C ∈ F ∧ C ⊆ B ∧ ¬ B ⊆ C := by
  have h := (cf31ARRTWOriginalChildren_mem31 F B C).mp hC
  obtain ⟨hsub,hne⟩ := ssubset_iff_subset_ne.mp h.2.1
  exact ⟨h.1,hsub,fun hs => hne (Finset.Subset.antisymm hsub hs)⟩

#print axioms cf31ARRTWOriginalChildren_cover31
#print axioms cf31ARRTWOriginalChildren_disjoint31
#print axioms cf31ARRTWOriginalChildren_proper31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
