import HigherReconstruction.DiagonalBRTVLiteralCOSRawCobarOneBlockDifferential21
import HigherReconstruction.DiagonalBRTVLiteralCOSRawCobarWordCoordinates21

/-! Unary vanishing alone closes a literal singleton in the checked raw
cobar. Neither a global unit nor a new relative quotient is assumed. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
open scoped Classical
variable {k : Type} [Field k] {J : ℤ → Type}

theorem rawCobDifferential_singleton_ofUnary21 (m : Ops k (Sigma J))
    (a : Sigma J) (h : m [a] = 0) :
    rawCobDifferential21 m (bareCobOneBlock21 k [a]) = 0 := by
  have hsites : insertionSites [a] = [([], [a], [])] := rfl
  have hb : insertionBar (susp J) m (word [a]) = 0 := by
    rw [insertionBar_word, hsites]
    simp [insertAt, h]
  have hsplit : rawCobSplitOperator21 k J (word [a]) = 0 := by
    rw [rawCobSplitOperator_word21]
    change bareCobSplit21 k [] [a] + (bareCobSplit21 k [a] [] + 0) = 0
    simp [bareCobSplit21, bareCobOneBlock21]
  rw [← bareCobOneBlockLinear_word21, rawCobDifferential_oneBlock_word21,
    hb, hsplit, map_zero, sub_zero]

theorem rawCobWordCoordinates_singleton21 (a : Sigma J) :
    rawCobWordCoordinates21 k J (bareCobOneBlock21 k [a]) =
      word [⟨[a], List.cons_ne_nil _ _⟩] := by
  rw [bareCobOneBlock21, dif_neg (List.cons_ne_nil _ _)]
  exact rawCobWordCoordinates_block21 (k:=k) _

#print axioms rawCobDifferential_singleton_ofUnary21
#print axioms rawCobWordCoordinates_singleton21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
