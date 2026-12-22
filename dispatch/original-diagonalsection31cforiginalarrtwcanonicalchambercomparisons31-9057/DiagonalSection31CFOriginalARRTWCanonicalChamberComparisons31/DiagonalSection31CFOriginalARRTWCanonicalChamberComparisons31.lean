import HigherReconstruction.DiagonalSection31CFOriginalARRTWCanonicalLeastInvariantAncestor31
import HigherReconstruction.DiagonalSection31CFOriginalARRTWOriginalChamberFactorOrder31

/-! Read exactly the signed pair of leaves which fixes the real
open chamber, at its own separating canonical ancestor. A real
pair is the original ordered pair; an upper-reflected pair is
the original doubled pair with the reflected one first. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

variable {b n : ℕ}

private theorem cf31ARRTWCanonicalLeastPair_sep31
    (w : CF31ARRTWEllipsoidProduct31 b n) (hw : w ∈ cf31ARRTWOpenEllipsoidClosure31 b n)
    (i j : CFDoubleLabels31 b n) (ne : i ≠ j)
    (inv : ({i,j} : Finset (CFDoubleLabels31 b n)).map
      (cf31ARRTWDoubledConjugate31 b n).toEmbedding = {i,j}) :
    ∃ B : CF31ARRTWRetainedSubset31 b n, B.val ∈ cf31ARRTWCanonicalNestedFamily31 w ∧
      B.val.map (cf31ARRTWDoubledConjugate31 b n).toEmbedding = B.val ∧
      ∃ (hi : i ∈ B.val) (hj : j ∈ B.val),
        (w B).val ⟨i,hi⟩ ≠ (w B).val ⟨j,hj⟩ := by
  classical
  let S : CF31ARRTWRetainedSubset31 b n := ⟨{i,j},by simp [ne]⟩
  obtain ⟨B,hBF,hB,hSB,_,I,J,hij⟩ := cf31ARRTWCanonicalLeastInvariantAncestor31 w hw S inv
  have hi : i ∈ B.val := hSB (Finset.mem_insert_self ..)
  have hj : j ∈ B.val := hSB (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  refine ⟨B,hBF,hB,hi,hj,?_⟩
  intro e
  have same (k : ↥S.val) : (w B).val ⟨k.val,hSB k.property⟩ = (w B).val ⟨i,hi⟩ := by
    have hk : k.val = i ∨ k.val = j := by
      simpa only [S,Finset.mem_insert,Finset.mem_singleton] using k.property
    rcases hk with hk | hk
    · exact congrArg (w B).val (Subtype.ext hk)
    · exact (congrArg (w B).val (Subtype.ext hk : (⟨k.val,hSB k.property⟩ : ↥B.val) = ⟨j,hj⟩)).trans e.symm
  exact hij ((same I).trans (same J).symm)

theorem cf31ARRTWCanonicalAerialComparison31
    (w : CF31ARRTWEllipsoidProduct31 b n) (hw : w ∈ cf31ARRTWOpenEllipsoidClosure31 b n)
    (i : Fin (b+1)) :
    ∃ B : CF31ARRTWRetainedSubset31 b n, B.val ∈ cf31ARRTWCanonicalNestedFamily31 w ∧
      ∃ (hi : .inr (.inl i) ∈ B.val) (hj : .inl i ∈ B.val),
        ((w B).val ⟨.inr (.inl i),hi⟩).2 < ((w B).val ⟨.inl i,hj⟩).2 := by
  let p : CFDoubleLabels31 b n := .inr (.inl i)
  let q : CFDoubleLabels31 b n := .inl i
  have ne : p ≠ q := fun h => Sum.noConfusion h
  have inv : ({p,q} : Finset (CFDoubleLabels31 b n)).map
      (cf31ARRTWDoubledConjugate31 b n).toEmbedding = {p,q} := by
    classical
    rw [Finset.map_insert,Finset.map_singleton]
    change ({q,p} : Finset (CFDoubleLabels31 b n)) = {p,q}
    ext k
    simp only [Finset.mem_insert,Finset.mem_singleton,or_comm]
  obtain ⟨B,hBF,hB,hp,hq,hne⟩ := cf31ARRTWCanonicalLeastPair_sep31 w hw p q ne inv
  exact ⟨B,hBF,hp,hq,cf31ARRTWOriginalAerialPairSeparatedHeight31
    B hB w hw i hq hp hne.symm⟩

theorem cf31ARRTWCanonicalGroundComparison31
    (w : CF31ARRTWEllipsoidProduct31 b n) (hw : w ∈ cf31ARRTWOpenEllipsoidClosure31 b n)
    (i j : Fin n) (hij : i < j) :
    ∃ B : CF31ARRTWRetainedSubset31 b n, B.val ∈ cf31ARRTWCanonicalNestedFamily31 w ∧
      ∃ (hi : .inr (.inr i) ∈ B.val) (hj : .inr (.inr j) ∈ B.val),
        ((w B).val ⟨.inr (.inr i),hi⟩).1 < ((w B).val ⟨.inr (.inr j),hj⟩).1 := by
  let p : CFDoubleLabels31 b n := .inr (.inr i)
  let q : CFDoubleLabels31 b n := .inr (.inr j)
  have ne : p ≠ q := fun e => hij.ne (Sum.inr.inj (Sum.inr.inj e))
  have inv : ({p,q} : Finset (CFDoubleLabels31 b n)).map
      (cf31ARRTWDoubledConjugate31 b n).toEmbedding = {p,q} := by
    classical
    simp only [Finset.map_insert,Finset.map_singleton]
    rfl
  obtain ⟨B,hBF,hB,hp,hq,hne⟩ := cf31ARRTWCanonicalLeastPair_sep31 w hw p q ne inv
  exact ⟨B,hBF,hp,hq,cf31ARRTWOriginalGroundPairSeparatedOrder31 B hB w hw i j hij hp hq hne⟩

#print axioms cf31ARRTWCanonicalAerialComparison31
#print axioms cf31ARRTWCanonicalGroundComparison31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
