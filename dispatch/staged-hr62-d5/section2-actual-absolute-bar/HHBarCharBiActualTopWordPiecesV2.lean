import HigherReconstruction.HHBarCharBiActualTopWordExtension

/-! The two endpoints and the actual middle word of a literal top-side
basis word, including the original suspended-degree arithmetic. -/
noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar

open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap

variable {A : Type*} {g : A → ℤ}

structure ActualTopWordPieces {n : ℕ} {q : ℤ} (i : actualTopWordIndexSet g n q) where
  firstAtom : A
  middleWord : List A
  lastAtom : A
  word_eq : [firstAtom] ++ middleWord ++ [lastAtom] = FreeMonoid.toList i.val
  middle_length : middleWord.length = n
  ordinary_degree : (g firstAtom+1) + degree g middleWord + (g lastAtom+1) = q

private theorem actualTopWordPieces_nonempty {n : ℕ} {q : ℤ} (i : actualTopWordIndexSet g n q) :
    Nonempty (ActualTopWordPieces i) := by
  have hlen : (FreeMonoid.toList i.val).length = n+2 := i.property.1
  generalize hw : FreeMonoid.toList i.val = w at hlen
  cases w with
  | nil =>
    have h : 0 = n+2 := hlen
    omega
  | cons a t =>
    cases ht : t.reverse with
    | nil =>
      have e : t = [] := by
        simpa only [List.reverse_reverse,List.reverse_nil] using congrArg List.reverse ht
      have h : 1 = n+2 := by
        rw [e] at hlen
        exact hlen
      omega
    | cons c v =>
      have e : t = v.reverse ++ [c] := by
        simpa only [List.reverse_reverse,List.reverse_cons] using congrArg List.reverse ht
      have eword : [a] ++ v.reverse ++ [c] = FreeMonoid.toList i.val := by
        rw [hw,e]
        simp
      refine ⟨⟨a,v.reverse,c,eword,?_,?_⟩⟩
      · simp only [e,List.length_cons,List.length_append,List.length_nil] at hlen
        omega
      · have hd : degree g ([a] ++ v.reverse ++ [c]) = q-2 :=
          (congrArg (degree g) eword).trans i.property.2
        have ha : degree g [a] = g a := by simp [degree]
        have hc : degree g [c] = g c := by simp [degree]
        rw [degree_append,degree_append,ha,hc] at hd
        omega

def actualTopWordPieces {n : ℕ} {q : ℤ} (i : actualTopWordIndexSet g n q) : ActualTopWordPieces i :=
  Classical.choice (actualTopWordPieces_nonempty i)

#print axioms actualTopWordPieces
end HigherReconstruction.Characteristic.DiagonalBar
