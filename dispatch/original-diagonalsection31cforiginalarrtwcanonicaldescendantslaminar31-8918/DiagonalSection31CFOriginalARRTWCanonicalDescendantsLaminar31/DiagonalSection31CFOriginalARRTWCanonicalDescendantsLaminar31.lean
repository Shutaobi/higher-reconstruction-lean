import HigherReconstruction.DiagonalSection31CFOriginalARRTWCanonicalCollisionAncestor31

/-! Any two actual ancestral chains of a fixed canonical factor either
stay nested or separate into two disjoint equality fibres. No external
nested family or ordering of the original labels is assumed. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

variable {b n : ℕ}

theorem cf31ARRTWCanonicalDescendant_subset31
    (w : CF31ARRTWEllipsoidProduct31 b n) {A B : CF31ARRTWRetainedSubset31 b n}
    (h : Relation.ReflTransGen (cf31ARRTWCollidesInto31 w) A B) : B.val ⊆ A.val := by
  induction h with
  | refl => exact fun _ hj => hj
  | tail _ step ih =>
    obtain ⟨i,e⟩ := step
    have hsub := (ssubset_iff_subset_ne.mp (cf31ARRTWCollisionChild_ssubset31 w _ i)).1
    intro j hj
    exact ih (hsub (e ▸ hj))

theorem cf31ARRTWCanonicalSibling_eqOrDisjoint31
    (w : CF31ARRTWEllipsoidProduct31 b n) {R A B : CF31ARRTWRetainedSubset31 b n}
    (hA : cf31ARRTWCollidesInto31 w R A) (hB : cf31ARRTWCollidesInto31 w R B) :
    A = B ∨ Disjoint A.val B.val := by
  obtain ⟨i,hi⟩ := hA
  obtain ⟨j,hj⟩ := hB
  by_cases e : (w R).val i = (w R).val j
  · exact Or.inl (Subtype.ext (hi.trans ((cf31ARRTWCollisionChild_congr31 w R i j e).trans hj.symm)))
  · exact Or.inr (hi.symm ▸ hj.symm ▸ cf31ARRTWCollisionChild_disjoint31 w R i j e)

theorem cf31ARRTWCanonicalDescendants_laminar31
    (w : CF31ARRTWEllipsoidProduct31 b n) (R A B : CF31ARRTWRetainedSubset31 b n)
    (hA : Relation.ReflTransGen (cf31ARRTWCollidesInto31 w) R A)
    (hB : Relation.ReflTransGen (cf31ARRTWCollidesInto31 w) R B) :
    A.val ⊆ B.val ∨ B.val ⊆ A.val ∨ Disjoint A.val B.val := by
  induction hA using Relation.ReflTransGen.head_induction_on with
  | refl => exact Or.inr (Or.inl (cf31ARRTWCanonicalDescendant_subset31 w hB))
  | @head X Y hXY hY ih =>
    rcases hB.cases_head with e | ⟨Z,hXZ,hZB⟩
    · subst X
      exact Or.inl (cf31ARRTWCanonicalDescendant_subset31 w (hY.head hXY))
    · rcases cf31ARRTWCanonicalSibling_eqOrDisjoint31 w hXY hXZ with e | e
      · exact ih (e.symm ▸ hZB)
      · have a := cf31ARRTWCanonicalDescendant_subset31 w hY
        have b := cf31ARRTWCanonicalDescendant_subset31 w hZB
        exact Or.inr (Or.inr (Finset.disjoint_left.mpr
          (fun _ja hja hjb => (Finset.disjoint_left.mp e) (a hja) (b hjb))))

#print axioms cf31ARRTWCanonicalDescendant_subset31
#print axioms cf31ARRTWCanonicalSibling_eqOrDisjoint31
#print axioms cf31ARRTWCanonicalDescendants_laminar31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
