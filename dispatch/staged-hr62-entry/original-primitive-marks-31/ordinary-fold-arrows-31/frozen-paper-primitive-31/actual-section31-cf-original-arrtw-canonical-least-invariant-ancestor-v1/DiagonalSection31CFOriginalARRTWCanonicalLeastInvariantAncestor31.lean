import HigherReconstruction.DiagonalSection31CFOriginalARRTWCanonicalNestedConjugate31
import HigherReconstruction.DiagonalSection31CFOriginalARRTWRetainedLeastAncestor31

/-! For a σ-stable original retained set (in particular, a real pair
or a genuine aerial label and its reflected copy), its smallest
canonical ancestor is σ-stable, and actually separates two of its
leaves. This is not a σ-stable choice assumed of a chart. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

variable {b n : ℕ}

theorem cf31ARRTWCanonicalLeastInvariantAncestor31
    (w : CF31ARRTWEllipsoidProduct31 b n) (hw : w ∈ cf31ARRTWOpenEllipsoidClosure31 b n)
    (S : CF31ARRTWRetainedSubset31 b n)
    (hS : S.val.map (cf31ARRTWDoubledConjugate31 b n).toEmbedding = S.val) :
    ∃ B : CF31ARRTWRetainedSubset31 b n, B.val ∈ cf31ARRTWCanonicalNestedFamily31 w ∧
      B.val.map (cf31ARRTWDoubledConjugate31 b n).toEmbedding = B.val ∧
      ∃ hSB : S.val ⊆ B.val,
        (∀ C ∈ cf31ARRTWCanonicalNestedFamily31 w, S.val ⊆ C → B.val ⊆ C) ∧
        ∃ i j : ↥S.val, (w B).val ⟨i.val,hSB i.property⟩ ≠ (w B).val ⟨j.val,hSB j.property⟩ := by
  classical
  let F := cf31ARRTWCanonicalNestedFamily31 w
  let m (C : Finset (CFDoubleLabels31 b n)) := C.map (cf31ARRTWDoubledConjugate31 b n).toEmbedding
  have laminar (U : Finset (CFDoubleLabels31 b n)) (hU : U ∈ F)
      (V : Finset (CFDoubleLabels31 b n)) (hV : V ∈ F) :
      U ⊆ V ∨ V ⊆ U ∨ Disjoint U V := cf31ARRTWCanonicalNestedFamily_laminar31 w U V hU hV
  obtain ⟨A,hA,hSA,minA⟩ :=
    cf31ARRTW_originalRetainedLeastAncestor31 F (cf31ARRTWCanonicalNestedFamily_root31 w) laminar S
  have hn : 1 < A.card := lt_of_lt_of_le S.property (Finset.card_le_card hSA)
  let B : CF31ARRTWRetainedSubset31 b n := ⟨A,hn⟩
  have msub {U V : Finset (CFDoubleLabels31 b n)} (h : U ⊆ V) : m U ⊆ m V := by
    intro j hj
    obtain ⟨i,hi,e⟩ := Finset.mem_map.mp hj
    exact Finset.mem_map.mpr ⟨i,h hi,e⟩
  have hmA : m A ∈ F := (cf31ARRTWCanonicalNestedFamily_conjugate31 w hw A).mpr hA
  have hSmA : S.val ⊆ m A := by
    have h := msub hSA
    change m S.val = S.val at hS
    rw [hS] at h
    exact h
  have hAm : A ⊆ m A := minA _ hmA hSmA
  have hmA' : m A ⊆ A := by
    have h := msub hAm
    have e : m (m A) = A := cf31ARRTWDoubleConjugate_finset_involutive31 A
    rw [e] at h
    exact h
  have invB : m B.val = B.val := Finset.Subset.antisymm hmA' hAm
  obtain ⟨T,hBT,hST,i,j,hij⟩ := cf31ARRTWCanonicalCollisionAncestor31 w B S hSA
  have hT : T.val ∈ F := (cf31ARRTWCanonicalNestedFamily_memRetained31 w T).mpr
    (((cf31ARRTWCanonicalNestedFamily_memRetained31 w B).mp hA).trans hBT)
  have e : T = B := Subtype.ext (Finset.Subset.antisymm
    (cf31ARRTWCanonicalDescendant_subset31 w hBT) (minA T.val hT hST))
  subst T
  exact ⟨B,hA,invB,hSA,minA,i,j,hij⟩

#print axioms cf31ARRTWCanonicalLeastInvariantAncestor31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
