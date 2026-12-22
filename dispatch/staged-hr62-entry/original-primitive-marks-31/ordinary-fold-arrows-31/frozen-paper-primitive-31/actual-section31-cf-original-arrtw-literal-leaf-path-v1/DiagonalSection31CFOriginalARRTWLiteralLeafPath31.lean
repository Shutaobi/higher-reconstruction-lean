import HigherReconstruction.DiagonalSection31CFOriginalARRTWLiteralChildFamily31
import Mathlib.Data.List.Sort

/-! The finite leaf path in the given ARRTW nested family. A path
contains precisely the original labelled nodes through that leaf,
from the outermost to its singleton; cardinal sorting is merely an
enumerator for the strict inclusion order on this chain. No arbitrary
enumeration or independent partition of the chart labels is supplied. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

variable {b n : ℕ}

def cf31ARRTWOriginalLeafPath31
    (F : Finset (Finset (CFDoubleLabels31 b n))) (i : CFDoubleLabels31 b n) :
    List (Finset (CFDoubleLabels31 b n)) := by
  classical
  exact (F.filter (fun C => i ∈ C)).toList.mergeSort (fun X Y => decide (Y.card ≤ X.card))

theorem cf31ARRTWOriginalLeafPath_mem31
    (F : Finset (Finset (CFDoubleLabels31 b n))) (i : CFDoubleLabels31 b n)
    (B : Finset (CFDoubleLabels31 b n)) :
    B ∈ cf31ARRTWOriginalLeafPath31 F i ↔ B ∈ F ∧ i ∈ B := by
  classical
  unfold cf31ARRTWOriginalLeafPath31
  exact List.mem_mergeSort.trans (Finset.mem_toList.trans Finset.mem_filter)

theorem cf31ARRTWOriginalLeafPath_order31
    (F : Finset (Finset (CFDoubleLabels31 b n))) (i : CFDoubleLabels31 b n)
    (laminar : ∀ X ∈ F, ∀ Y ∈ F, X ⊆ Y ∨ Y ⊆ X ∨ Disjoint X Y) :
    (cf31ARRTWOriginalLeafPath31 F i).Sorted (fun X Y => Y ⊂ X) := by
  classical
  let order : Finset (CFDoubleLabels31 b n) → Finset (CFDoubleLabels31 b n) → Bool :=
    fun X Y => decide (Y.card ≤ X.card)
  let t := (F.filter (fun C => i ∈ C)).toList
  have e : cf31ARRTWOriginalLeafPath31 F i = t.mergeSort order := rfl
  have hBool : (t.mergeSort order).Pairwise (fun X Y => order X Y = true) := by
    apply List.sorted_mergeSort
    · intro X Y Z p q
      exact decide_eq_true (show Z.card ≤ X.card from
        le_trans (of_decide_eq_true q) (of_decide_eq_true p))
    · intro X Y
      change decide (Y.card ≤ X.card) || decide (X.card ≤ Y.card)
      rcases le_total Y.card X.card with h | h
      · rw [decide_eq_true h, Bool.true_or]
      · rw [decide_eq_true h, Bool.or_true]
  have hN : (t.mergeSort order).Nodup :=
    (List.mergeSort_perm t order).nodup_iff.mpr (Finset.nodup_toList _)
  have hle : (cf31ARRTWOriginalLeafPath31 F i).Pairwise (fun X Y => Y.card ≤ X.card) := by
    rw [e]
    exact hBool.imp (fun h => of_decide_eq_true h)
  have hn : (cf31ARRTWOriginalLeafPath31 F i).Nodup := e.symm ▸ hN
  change (cf31ARRTWOriginalLeafPath31 F i).Pairwise (fun X Y => Y ⊂ X)
  refine List.Pairwise.imp_of_mem ?_ (hle.and hn)
  intro X Y hX hY h
  obtain ⟨hXF,hiX⟩ := (cf31ARRTWOriginalLeafPath_mem31 F i X).mp hX
  obtain ⟨hYF,hiY⟩ := (cf31ARRTWOriginalLeafPath_mem31 F i Y).mp hY
  rcases laminar X hXF Y hYF with p | q | r
  · exact False.elim (not_lt_of_ge h.1 (Finset.card_lt_card
      (ssubset_iff_subset_ne.mpr ⟨p,h.2⟩)))
  · exact ssubset_iff_subset_ne.mpr ⟨q,Ne.symm h.2⟩
  · exact False.elim ((Finset.disjoint_left.mp r) hiX hiY)

#print axioms cf31ARRTWOriginalLeafPath_mem31
#print axioms cf31ARRTWOriginalLeafPath_order31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
