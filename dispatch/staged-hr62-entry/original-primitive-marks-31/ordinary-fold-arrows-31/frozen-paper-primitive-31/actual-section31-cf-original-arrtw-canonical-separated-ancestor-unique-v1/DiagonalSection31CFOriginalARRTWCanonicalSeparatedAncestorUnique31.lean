import HigherReconstruction.DiagonalSection31CFOriginalARRTWCanonicalNestedReachIff31

/-! With a fixed genuine finite descendant tree, exact least ancestor
is determined by the original carrier labels, and is independent of
a choice of two separating leaves. The already checked minimum
witness can therefore be reused to read the same factor. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

variable {b n : ℕ}

theorem cf31ARRTWCanonicalSeparatedAncestor_unique31
    (w : CF31ARRTWEllipsoidProduct31 b n) (B C S : CF31ARRTWRetainedSubset31 b n)
    (hB : B.val ∈ cf31ARRTWCanonicalNestedFamily31 w)
    (hC : C.val ∈ cf31ARRTWCanonicalNestedFamily31 w)
    (hSB : S.val ⊆ B.val) (hSC : S.val ⊆ C.val)
    (hBsep : ∃ i j : ↥S.val, (w B).val ⟨i.val,hSB i.property⟩ ≠ (w B).val ⟨j.val,hSB j.property⟩)
    (hCsep : ∃ i j : ↥S.val, (w C).val ⟨i.val,hSC i.property⟩ ≠ (w C).val ⟨j.val,hSC j.property⟩) : B = C := by
  have stop {B C : CF31ARRTWRetainedSubset31 b n}
      (h : Relation.ReflTransGen (cf31ARRTWCollidesInto31 w) B C)
      (hSB : S.val ⊆ B.val) (hSC : S.val ⊆ C.val)
      (hsep : ∃ i j : ↥S.val, (w B).val ⟨i.val,hSB i.property⟩ ≠ (w B).val ⟨j.val,hSB j.property⟩) : B = C := by
    rcases h.cases_head with e | ⟨T,hBT,hTC⟩
    · exact e
    · obtain ⟨k,hk⟩ := hBT
      have hST : S.val ⊆ T.val := fun _ hj => (cf31ARRTWCanonicalDescendant_subset31 w hTC) (hSC hj)
      obtain ⟨i,j,hij⟩ := hsep
      have x := (cf31ARRTWCollisionChild_mem31 w B k ⟨i.val,hSB i.property⟩).mp (hk ▸ hST i.property)
      have y := (cf31ARRTWCollisionChild_mem31 w B k ⟨j.val,hSB j.property⟩).mp (hk ▸ hST j.property)
      exact False.elim (hij (x.trans y.symm))
  rcases cf31ARRTWCanonicalNestedFamily_laminar31 w B.val C.val hB hC with e | e | e
  · exact (stop ((cf31ARRTWCanonicalNestedFamily_reaches_iff31 w C B hC hB).mpr e) hSC hSB hCsep).symm
  · exact stop ((cf31ARRTWCanonicalNestedFamily_reaches_iff31 w B C hB hC).mpr e) hSB hSC hBsep
  · obtain ⟨i,hi⟩ := Finset.card_pos.mp (lt_trans Nat.zero_lt_one S.property)
    exact False.elim ((Finset.disjoint_left.mp e) (hSB hi) (hSC hi))

#print axioms cf31ARRTWCanonicalSeparatedAncestor_unique31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
