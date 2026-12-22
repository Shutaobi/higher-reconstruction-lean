import HigherReconstruction.DiagonalSection31CFOriginalARRTWCanonicalNestedConjugate31

/-! Every proper nonempty original cluster in a canonical finite
ARRTW tree has one genuine parent; the original reflection maps
this precise parent to the parent of the reflected cluster.
No parent data or duplicate boundary radial variables are supplied. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

variable {b n : ℕ}

theorem cf31ARRTWOriginalParent_existsUnique31
    (F : Finset (Finset (CFDoubleLabels31 b n)))
    (root : (Finset.univ : Finset (CFDoubleLabels31 b n)) ∈ F)
    (laminar : ∀ A ∈ F, ∀ B ∈ F, A ⊆ B ∨ B ⊆ A ∨ Disjoint A B)
    (S : Finset (CFDoubleLabels31 b n)) (hS : S ∈ F) (nonempty : S.Nonempty)
    (proper : S ≠ Finset.univ) :
    ∃! P : Finset (CFDoubleLabels31 b n), P ∈ F ∧ S ∈ cf31ARRTWOriginalChildren31 F P := by
  classical
  let Q (q : ℕ) := ∃ P : Finset (CFDoubleLabels31 b n), P ∈ F ∧ S ⊂ P ∧ P.card = q
  have hex : ∃ n, Q n := ⟨Finset.univ.card,Finset.univ,root,
    ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _,proper⟩,rfl⟩
  obtain ⟨P,hP,hs,hsize⟩ := Nat.find_spec hex
  have hp : S ∈ cf31ARRTWOriginalChildren31 F P := by
    refine (cf31ARRTWOriginalChildren_mem31 F P S).mpr ⟨hS,hs,?_⟩
    intro T hT hST hTP
    have hm : Nat.find hex ≤ T.card := Nat.find_min' hex ⟨T,hT,hST,rfl⟩
    rw [← hsize] at hm
    exact (not_le_of_gt (Finset.card_lt_card hTP)) hm
  refine ⟨P,⟨hP,hp⟩,?_⟩
  rintro T ⟨hT,ht⟩
  have ct := (cf31ARRTWOriginalChildren_mem31 F T S).mp ht
  have cp := (cf31ARRTWOriginalChildren_mem31 F P S).mp hp
  rcases laminar T hT P hP with h | h | h
  · by_contra ne
    exact (cp.2.2 T hT ct.2.1) (ssubset_iff_subset_ne.mpr ⟨h,ne⟩)
  · by_contra ne
    exact (ct.2.2 P hP cp.2.1) (ssubset_iff_subset_ne.mpr ⟨h,Ne.symm ne⟩)
  · obtain ⟨i,hi⟩ := nonempty
    exact False.elim ((Finset.disjoint_left.mp h) ((ssubset_iff_subset_ne.mp ct.2.1).1 hi)
      ((ssubset_iff_subset_ne.mp cp.2.1).1 hi))

theorem cf31ARRTWCanonicalChild_memConjugate31
    (w : CF31ARRTWEllipsoidProduct31 b n) (hw : w ∈ cf31ARRTWOpenEllipsoidClosure31 b n)
    (P C : Finset (CFDoubleLabels31 b n)) (hC : C ∈ cf31ARRTWOriginalChildren31
      (cf31ARRTWCanonicalNestedFamily31 w) P) :
    let f := (cf31ARRTWDoubledConjugate31 b n).toEmbedding
    C.map f ∈ cf31ARRTWOriginalChildren31 (cf31ARRTWCanonicalNestedFamily31 w) (P.map f) := by
  intro f
  let F := cf31ARRTWCanonicalNestedFamily31 w
  let m (S : Finset (CFDoubleLabels31 b n)) := S.map f
  have mI (S : Finset (CFDoubleLabels31 b n)) : m (m S) = S :=
    cf31ARRTWDoubleConjugate_finset_involutive31 S
  have msub (A B : Finset (CFDoubleLabels31 b n)) (h : A ⊆ B) : m A ⊆ m B := by
    intro j hj
    obtain ⟨i,hi,e⟩ := Finset.mem_map.mp hj
    exact Finset.mem_map.mpr ⟨i,h hi,e⟩
  have ml (A B : Finset (CFDoubleLabels31 b n)) (h : A ⊂ B) : m A ⊂ m B := by
    obtain ⟨hle,hne⟩ := ssubset_iff_subset_ne.mp h
    exact ssubset_iff_subset_ne.mpr ⟨msub A B hle,fun e => hne (by
      simpa only [mI] using congrArg m e)⟩
  obtain ⟨hCF,hCP,hmax⟩ := (cf31ARRTWOriginalChildren_mem31 F P C).mp hC
  refine (cf31ARRTWOriginalChildren_mem31 F (m P) (m C)).mpr
    ⟨(cf31ARRTWCanonicalNestedFamily_conjugate31 w hw C).mpr hCF,ml C P hCP,?_⟩
  intro T hT hmCT hmTP
  apply hmax (m T) ((cf31ARRTWCanonicalNestedFamily_conjugate31 w hw T).mpr hT)
  · simpa only [mI] using ml (m C) T hmCT
  · simpa only [mI] using ml T (m P) hmTP

#print axioms cf31ARRTWOriginalParent_existsUnique31
#print axioms cf31ARRTWCanonicalChild_memConjugate31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
