import HigherReconstruction.DiagonalBRTVLiteralCOSRawCobarOneBlockDifferential21

/-! The two-letter raw equation on the checked cobar presentation.
The left singleton contributes its original suspended sign; both empty
ends still contribute zero. There is no assumption on a mixed target. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
open scoped Classical
variable {k : Type} [Field k] {J : ℤ → Type}

theorem rawCobOrderedPairDifferential21 (m : Ops k (Sigma J)) (a b : Sigma J)
    (ha : m [a] = 0) (hb : m [b] = 0) :
    rawCobDifferential21 m (bareCobOneBlock21 k [a,b]) =
      bareCobOneBlockLinear21 k (letter (m [a,b])) -
        koszulSign k (susp J a) • (bareCobOneBlock21 k [a] * bareCobOneBlock21 k [b]) := by
  have hsites : insertionSites [a,b] = [([], [a], [b]), ([], [a,b], []), ([a], [b], [])] := rfl
  have hB : insertionBar (susp J) m (word [a,b]) = letter (m [a,b]) := by
    rw [insertionBar_word, hsites]
    simp [insertAt, ha, hb, degree, koszulSign, word_nil]
  have hsplits : splits [a,b] = [([], [a,b]), ([a], [b]), ([a,b], [])] := rfl
  have hS : rawCobSplitOperator21 k J (word [a,b]) =
      koszulSign k (susp J a) • (bareCobOneBlock21 k [a] * bareCobOneBlock21 k [b]) := by
    rw [rawCobSplitOperator_word21, hsplits]
    simp [bareCobSplit21, bareCobOneBlock21, degree]
  rw [← bareCobOneBlockLinear_word21, rawCobDifferential_oneBlock_word21, hB, hS]

#print axioms rawCobOrderedPairDifferential21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
