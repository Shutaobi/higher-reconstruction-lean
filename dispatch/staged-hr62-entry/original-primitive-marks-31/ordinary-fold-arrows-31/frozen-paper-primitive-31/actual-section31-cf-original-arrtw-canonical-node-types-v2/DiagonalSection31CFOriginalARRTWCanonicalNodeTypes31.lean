import HigherReconstruction.DiagonalSection31CFOriginalARRTWCanonicalNestedConjugate31
import HigherReconstruction.DiagonalSection31CFOriginalARRTWInvariantFactorChildTypes31

/-! The actual whole canonical tree's node classification in the
original ordered doubled chamber. It is inherited recursively
from finite equality fibres of invariant parents. The other
two classes are all-upper and all-lower literal nodes. Thus
each pair of Type-I nodes can be counted by its upper member,
and each Type-II node is counted once, not by an assumed orbit count. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

variable {b n : ℕ}

def cf31ARRTWCanonicalUpper31 (S : Finset (CFDoubleLabels31 b n)) : Prop :=
  ∀ i ∈ S, ∃ j : Fin (b+1), i = Sum.inl j

def cf31ARRTWCanonicalLower31 (S : Finset (CFDoubleLabels31 b n)) : Prop :=
  ∀ i ∈ S, ∃ j : Fin (b+1), i = Sum.inr (Sum.inl j)

private theorem cf31ARRTWInvariantFactor_negativeChild_lower31
    (B : CF31ARRTWRetainedSubset31 b n)
    (hB : B.val.map (cf31ARRTWDoubledConjugate31 b n).toEmbedding = B.val)
    (w : CF31ARRTWEllipsoidProduct31 b n) (hw : w ∈ cf31ARRTWOpenEllipsoidClosure31 b n)
    (c : ↥B.val) (hc : ((w B).val c).2 < 0) :
    cf31ARRTWCanonicalLower31 (cf31ARRTWCollisionChild31 w B c) := by
  intro j hj
  have hjB : j ∈ B.val := (ssubset_iff_subset_ne.mp (cf31ARRTWCollisionChild_ssubset31 w B c)).1 hj
  have he := congrArg Prod.snd ((cf31ARRTWCollisionChild_mem31 w B c ⟨j,hjB⟩).mp hj)
  have hn : ((w B).val ⟨j,hjB⟩).2 < 0 := he.symm ▸ hc
  rcases j with i | (i | i)
  · exact False.elim ((not_lt_of_ge (cf31ARRTWInvariantFactor_aerialHeight31 B hB i hjB w hw)) hn)
  · exact ⟨i,rfl⟩
  · rw [cf31ARRTWInvariantFactor_groundHeight31 B hB i hjB w hw] at hn
    exact False.elim ((lt_irrefl _) hn)

theorem cf31ARRTWCanonicalNode_types31
    (w : CF31ARRTWEllipsoidProduct31 b n) (hw : w ∈ cf31ARRTWOpenEllipsoidClosure31 b n)
    (B : CF31ARRTWRetainedSubset31 b n) (hB : B.val ∈ cf31ARRTWCanonicalNestedFamily31 w) :
    B.val.map (cf31ARRTWDoubledConjugate31 b n).toEmbedding = B.val ∨
      cf31ARRTWCanonicalUpper31 B.val ∨ cf31ARRTWCanonicalLower31 B.val := by
  let f := (cf31ARRTWDoubledConjugate31 b n).toEmbedding
  have hr : Relation.ReflTransGen (cf31ARRTWCollidesInto31 w) (cf31ARRTWWholeRetained31 b n) B :=
    (cf31ARRTWCanonicalNestedFamily_memRetained31 w B).mp hB
  induction hr with
  | refl =>
    left
    change (Finset.univ : Finset (CFDoubleLabels31 b n)).map f = Finset.univ
    apply Finset.eq_univ_of_forall
    intro j
    exact Finset.mem_map.mpr ⟨f j,Finset.mem_univ _,cf31ARRTWDoubleConjugate_involutive31 j⟩
  | @tail P S reach next ih =>
    obtain ⟨c,hc⟩ := next
    have sub : S.val ⊆ P.val :=
      hc.symm ▸ (ssubset_iff_subset_ne.mp (cf31ARRTWCollisionChild_ssubset31 w P c)).1
    rcases (ih ((cf31ARRTWCanonicalNestedFamily_memRetained31 w P).mpr reach)) with inv | pos | neg
    · rcases lt_trichotomy ((w P).val c).2 0 with hm | hz | hp
      · exact Or.inr (Or.inr (hc.symm ▸ cf31ARRTWInvariantFactor_negativeChild_lower31 P inv w hw c hm))
      · exact Or.inl (by
          rw [hc]
          exact cf31ARRTWInvariantFactor_zeroHeightChild_invariant31 P inv w hw c hz)
      · exact Or.inr (Or.inl (hc.symm ▸ cf31ARRTWInvariantFactor_positiveChild_upper31 P inv w hw c hp))
    · exact Or.inr (Or.inl (fun i hi => pos i (sub hi)))
    · exact Or.inr (Or.inr (fun i hi => neg i (sub hi)))

theorem cf31ARRTWCanonicalUpper_mapLower31
    (S : Finset (CFDoubleLabels31 b n)) (hS : cf31ARRTWCanonicalUpper31 S) :
    cf31ARRTWCanonicalLower31 (S.map (cf31ARRTWDoubledConjugate31 b n).toEmbedding) := by
  intro i hi
  obtain ⟨k,hk,e⟩ := Finset.mem_map.mp hi
  obtain ⟨j,hj⟩ := hS k hk
  exact ⟨j,e.symm.trans (congrArg (cf31ARRTWDoubledConjugate31 b n) hj)⟩

theorem cf31ARRTWCanonicalLower_mapUpper31
    (S : Finset (CFDoubleLabels31 b n)) (hS : cf31ARRTWCanonicalLower31 S) :
    cf31ARRTWCanonicalUpper31 (S.map (cf31ARRTWDoubledConjugate31 b n).toEmbedding) := by
  intro i hi
  obtain ⟨k,hk,e⟩ := Finset.mem_map.mp hi
  obtain ⟨j,hj⟩ := hS k hk
  exact ⟨j,e.symm.trans (congrArg (cf31ARRTWDoubledConjugate31 b n) hj)⟩

theorem cf31ARRTWCanonicalUpper_notLower31
    (S : Finset (CFDoubleLabels31 b n)) (ne : S.Nonempty) (hS : cf31ARRTWCanonicalUpper31 S) :
    ¬ cf31ARRTWCanonicalLower31 S := by
  rintro h
  obtain ⟨i,hi⟩ := ne
  obtain ⟨p,hp⟩ := hS i hi
  obtain ⟨q,hq⟩ := h i hi
  exact Sum.noConfusion (hp.symm.trans hq)

#print axioms cf31ARRTWCanonicalNode_types31
#print axioms cf31ARRTWCanonicalUpper_mapLower31
#print axioms cf31ARRTWCanonicalLower_mapUpper31
#print axioms cf31ARRTWCanonicalUpper_notLower31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
