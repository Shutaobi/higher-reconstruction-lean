import HigherReconstruction.DiagonalSection31CFOriginalARRTWCanonicalDescendantsLaminar31
import HigherReconstruction.DiagonalSection31CFOriginalARRTWWholeFactorInjective31
import HigherReconstruction.DiagonalSection31CFOriginalARRTWLiteralChildFamily31

/-! The literal finite nested family of a point in the original
canonical closure. Nonsingleton members are exactly the
descendants of the actual whole retained factor under equality
fibres, together with all original singleton leaves. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

variable {b n : ℕ}

def cf31ARRTWCanonicalNestedFamily31 (w : CF31ARRTWEllipsoidProduct31 b n) :
    Finset (Finset (CFDoubleLabels31 b n)) := by
  classical
  exact Finset.univ.filter (fun B =>
    (∃ i : CFDoubleLabels31 b n, B = {i}) ∨
      ∃ C : CF31ARRTWRetainedSubset31 b n, C.val = B ∧
        Relation.ReflTransGen (cf31ARRTWCollidesInto31 w) (cf31ARRTWWholeRetained31 b n) C)

theorem cf31ARRTWCanonicalNestedFamily_memRetained31 (w : CF31ARRTWEllipsoidProduct31 b n)
    (B : CF31ARRTWRetainedSubset31 b n) :
    B.val ∈ cf31ARRTWCanonicalNestedFamily31 w ↔
      Relation.ReflTransGen (cf31ARRTWCollidesInto31 w) (cf31ARRTWWholeRetained31 b n) B := by
  classical
  unfold cf31ARRTWCanonicalNestedFamily31
  constructor
  · intro h
    rcases (Finset.mem_filter.mp h).2 with ⟨i,e⟩ | ⟨C,e,hc⟩
    · have h := B.property
      rw [e,Finset.card_singleton] at h
      exact False.elim (lt_irrefl _ h)
    · have he : C = B := Subtype.ext e
      exact he ▸ hc
  · intro h
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inr ⟨B,rfl,h⟩⟩

theorem cf31ARRTWCanonicalNestedFamily_root31 (w : CF31ARRTWEllipsoidProduct31 b n) :
    (Finset.univ : Finset (CFDoubleLabels31 b n)) ∈ cf31ARRTWCanonicalNestedFamily31 w :=
  (cf31ARRTWCanonicalNestedFamily_memRetained31 w (cf31ARRTWWholeRetained31 b n)).mpr
    Relation.ReflTransGen.refl

theorem cf31ARRTWCanonicalNestedFamily_singleton31 (w : CF31ARRTWEllipsoidProduct31 b n)
    (i : CFDoubleLabels31 b n) : ({i} : Finset (CFDoubleLabels31 b n)) ∈ cf31ARRTWCanonicalNestedFamily31 w := by
  classical
  unfold cf31ARRTWCanonicalNestedFamily31
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inl ⟨i,rfl⟩⟩

theorem cf31ARRTWCanonicalNestedFamily_laminar31 (w : CF31ARRTWEllipsoidProduct31 b n)
    (B C : Finset (CFDoubleLabels31 b n))
    (hB : B ∈ cf31ARRTWCanonicalNestedFamily31 w) (hC : C ∈ cf31ARRTWCanonicalNestedFamily31 w) :
    B ⊆ C ∨ C ⊆ B ∨ Disjoint B C := by
  classical
  unfold cf31ARRTWCanonicalNestedFamily31 at hB hC
  rcases (Finset.mem_filter.mp hB).2 with ⟨i,rfl⟩ | ⟨U,rfl,hU⟩
  · by_cases h : i ∈ C
    · exact Or.inl (Finset.singleton_subset_iff.mpr h)
    · exact Or.inr (Or.inr (Finset.disjoint_singleton_left.mpr h))
  · rcases (Finset.mem_filter.mp hC).2 with ⟨j,rfl⟩ | ⟨V,rfl,hV⟩
    · by_cases h : j ∈ U.val
      · exact Or.inr (Or.inl (Finset.singleton_subset_iff.mpr h))
      · exact Or.inr (Or.inr (Finset.disjoint_singleton_right.mpr h))
    · exact cf31ARRTWCanonicalDescendants_laminar31 w (cf31ARRTWWholeRetained31 b n) U V hU hV

#print axioms cf31ARRTWCanonicalNestedFamily_memRetained31
#print axioms cf31ARRTWCanonicalNestedFamily_root31
#print axioms cf31ARRTWCanonicalNestedFamily_singleton31
#print axioms cf31ARRTWCanonicalNestedFamily_laminar31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
