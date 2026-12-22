import HigherReconstruction.DiagonalSection31CFOriginalARRTWCanonicalDescendantFirstChild31

/-! For the actual finite tree below one original root, subset
inclusion between nodes is exactly native reachability. This
upgrades mere laminarity to the correct published child/ancestor
meaning. No exterior labelling, no orientation assertion. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

variable {b n : ℕ}

private theorem cf31ARRTWCanonicalDescendants_comparePaths31
    (w : CF31ARRTWEllipsoidProduct31 b n) (R A B : CF31ARRTWRetainedSubset31 b n)
    (hA : Relation.ReflTransGen (cf31ARRTWCollidesInto31 w) R A)
    (hB : Relation.ReflTransGen (cf31ARRTWCollidesInto31 w) R B) :
    Relation.ReflTransGen (cf31ARRTWCollidesInto31 w) A B ∨
      Relation.ReflTransGen (cf31ARRTWCollidesInto31 w) B A ∨ Disjoint A.val B.val := by
  induction hA using Relation.ReflTransGen.head_induction_on with
  | refl => exact Or.inl hB
  | @head X Y hXY hY ih =>
    rcases hB.cases_head with e | ⟨Z,hXZ,hZB⟩
    · subst X
      exact Or.inr (Or.inl (hY.head hXY))
    · rcases cf31ARRTWCanonicalSibling_eqOrDisjoint31 w hXY hXZ with e | e
      · exact ih (e.symm ▸ hZB)
      · have a := cf31ARRTWCanonicalDescendant_subset31 w hY
        have b := cf31ARRTWCanonicalDescendant_subset31 w hZB
        exact Or.inr (Or.inr (Finset.disjoint_left.mpr
          (fun _ hja hjb => (Finset.disjoint_left.mp e) (a hja) (b hjb))))

theorem cf31ARRTWCanonicalNestedFamily_reaches_iff31
    (w : CF31ARRTWEllipsoidProduct31 b n) (A B : CF31ARRTWRetainedSubset31 b n)
    (hA : A.val ∈ cf31ARRTWCanonicalNestedFamily31 w) (hB : B.val ∈ cf31ARRTWCanonicalNestedFamily31 w) :
    Relation.ReflTransGen (cf31ARRTWCollidesInto31 w) A B ↔ B.val ⊆ A.val := by
  constructor
  · exact cf31ARRTWCanonicalDescendant_subset31 w
  · intro h
    have a := (cf31ARRTWCanonicalNestedFamily_memRetained31 w A).mp hA
    have reachB := (cf31ARRTWCanonicalNestedFamily_memRetained31 w B).mp hB
    rcases cf31ARRTWCanonicalDescendants_comparePaths31 w (cf31ARRTWWholeRetained31 b n) A B a reachB with e | e | e
    · exact e
    · have e' : A = B := Subtype.ext (Finset.Subset.antisymm (cf31ARRTWCanonicalDescendant_subset31 w e) h)
      subst B
      exact Relation.ReflTransGen.refl
    · obtain ⟨j,hj⟩ := Finset.card_pos.mp (lt_trans Nat.zero_lt_one B.property)
      exact False.elim ((Finset.disjoint_left.mp e) (h hj) hj)

#print axioms cf31ARRTWCanonicalNestedFamily_reaches_iff31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
