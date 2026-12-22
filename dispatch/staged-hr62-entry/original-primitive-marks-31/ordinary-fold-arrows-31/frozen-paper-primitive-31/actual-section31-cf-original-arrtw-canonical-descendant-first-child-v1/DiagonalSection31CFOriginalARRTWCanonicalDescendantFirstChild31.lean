import HigherReconstruction.DiagonalSection31CFOriginalARRTWCanonicalNestedFamily31

/-! Every reachable proper retained descendant lies in one first
canonical equality fibre. This identifies true children with the
maximal proper members of the same native finite family, rather
than introducing a bilaterally chosen notion of child. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

variable {b n : ℕ}

theorem cf31ARRTWCanonicalDescendant_firstChild31
    (w : CF31ARRTWEllipsoidProduct31 b n) (R A : CF31ARRTWRetainedSubset31 b n)
    (h : Relation.ReflTransGen (cf31ARRTWCollidesInto31 w) R A) (hne : A ≠ R) :
    ∃ C : CF31ARRTWRetainedSubset31 b n, cf31ARRTWCollidesInto31 w R C ∧
      Relation.ReflTransGen (cf31ARRTWCollidesInto31 w) C A ∧ A.val ⊆ C.val := by
  rcases h.cases_head with e | ⟨C,hRC,hCA⟩
  · exact False.elim (hne e.symm)
  · exact ⟨C,hRC,hCA,cf31ARRTWCanonicalDescendant_subset31 w hCA⟩

theorem cf31ARRTWCanonicalChild_maximalAmongDescendants31
    (w : CF31ARRTWEllipsoidProduct31 b n) {R C A : CF31ARRTWRetainedSubset31 b n}
    (hRC : cf31ARRTWCollidesInto31 w R C)
    (hRA : Relation.ReflTransGen (cf31ARRTWCollidesInto31 w) R A)
    (hCR : C.val ⊆ A.val) (hAR : A ≠ R) : A = C := by
  obtain ⟨T,hRT,hTA,hAT⟩ := cf31ARRTWCanonicalDescendant_firstChild31 w R A hRA hAR
  rcases cf31ARRTWCanonicalSibling_eqOrDisjoint31 w hRC hRT with h | h
  · subst T
    exact Subtype.ext (Finset.Subset.antisymm hAT hCR)
  · obtain ⟨i,hi⟩ := Finset.card_pos.mp (lt_trans Nat.zero_lt_one C.property)
    exact False.elim ((Finset.disjoint_left.mp h) hi (hAT (hCR hi)))

#print axioms cf31ARRTWCanonicalDescendant_firstChild31
#print axioms cf31ARRTWCanonicalChild_maximalAmongDescendants31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
