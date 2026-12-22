import HigherReconstruction.DiagonalBRTVLiteralCOSNormalizedCobarCleanWordTopRecurrence21
import HigherReconstruction.DiagonalBRTVLiteralCOSNormalizedCobarLengthProduct21
import HigherReconstruction.DiagonalBRTVLiteralCOSNormalizedCobarBlockDifferentialLength21
import HigherReconstruction.DiagonalBRTVLiteralCOSNormalizedCobarLengthPreserved21

/-! For the entire original ordered word, the residual of the actual
differential from its signed split expression strictly lowers the
letter length. The expression itself stays in the original level. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open BarTriangular BarVariation BarCoderivation BarMarked
variable {k : Type} [Field k] {J : ℤ → Type} (u : Sigma J) {m : Ops k (Sigma J)}

theorem normalizedCobCleanWordSplitResidual_lower21 (st : StrictMinimal (susp J) u m)
    (xs : List (CleanBlock21 u)) :
    normalizedCobDifferential21 u st (normalizedCobCleanWord21 k u xs) -
      normalizedCobCleanWordSplitValue21 k u xs ∈
        normalizedCobLengthAtMost21 k u ((xs.map fun b => b.val.val.length).sum-1) := by
  induction xs with
  | nil =>
    rw [normalizedCobCleanWordSplitResidual_nil21]
    exact Submodule.zero_mem _
  | cons b bs ih =>
    let n := b.val.val.length
    let p := (bs.map fun c => c.val.val.length).sum
    change normalizedCobDifferential21 u st (normalizedCobCleanWord21 k u (b::bs)) -
      normalizedCobCleanWordSplitValue21 k u (b::bs) ∈ normalizedCobLengthAtMost21 k u (n+p-1)
    rw [normalizedCobCleanWordSplitResidual_cons21]
    apply Submodule.add_mem
    · have hn : 0 < n := List.length_pos_iff.mpr b.val.property
      have hI : ((insertionSites b.val.val).map (projectedCobInsertionAt21 u m)).sum ∈
          normalizedCobLengthAtMost21 k u (n-1) :=
        normalizedCobInsertion_sumLengthLower21 u st.minimal b.val.val
      have hP := normalizedCobLengthAtMost_cleanWord21 (k:=k) u bs (le_rfl : p ≤ p)
      exact (normalizedCobLengthAtMost_mono21 u (by omega : n-1+p ≤ n+p-1))
        (normalizedCobLengthAtMost_mul21 u hI hP)
    · have hTail : normalizedBlock21 (k:=k) u b.val *
        (normalizedCobDifferential21 u st (normalizedCobCleanWord21 k u bs) -
          normalizedCobCleanWordSplitValue21 k u bs) ∈
            normalizedCobLengthAtMost21 k u (n+p-1) := by
        by_cases he : bs = []
        · rw [he,normalizedCobCleanWordSplitResidual_nil21,mul_zero]
          exact Submodule.zero_mem _
        · have hp : 0 < p := by
            cases bs with
            | nil => exact (he rfl).elim
            | cons c cs =>
              change 0 < c.val.val.length + (cs.map fun d => d.val.val.length).sum
              have hc := List.length_pos_iff.mpr c.val.property
              omega
          have hB : normalizedBlock21 (k:=k) u b.val ∈ normalizedCobLengthAtMost21 k u n := by
            rw [← projectedCobOneBlock_nonempty21 u b.val.val b.val.property]
            exact normalizedCobLengthAtMost_projectedBlock21 u b.val.val (le_rfl : n ≤ n)
          exact (normalizedCobLengthAtMost_mono21 u (by omega : n+(p-1) ≤ n+p-1))
            (normalizedCobLengthAtMost_mul21 u hB ih)
      unfold DiagonalWeights.twist
      split
      · exact hTail
      · exact Submodule.neg_mem _ hTail

theorem normalizedCobCleanWordSplitValue_length21 (st : StrictMinimal (susp J) u m)
    (xs : List (CleanBlock21 u)) :
    normalizedCobCleanWordSplitValue21 k u xs ∈
      normalizedCobLengthAtMost21 k u ((xs.map fun b => b.val.val.length).sum) := by
  let n := (xs.map fun b => b.val.val.length).sum
  have hP := normalizedCobLengthAtMost_cleanWord21 (k:=k) u xs (le_rfl : n ≤ n)
  have hd := normalizedCobLengthAtMost_d_stable21 u st n hP
  have hr := (normalizedCobLengthAtMost_mono21 u (Nat.sub_le n 1))
    (normalizedCobCleanWordSplitResidual_lower21 u st xs)
  have h := Submodule.sub_mem (normalizedCobLengthAtMost21 k u n) hd hr
  simpa only [sub_sub_cancel] using h

#print axioms normalizedCobCleanWordSplitResidual_lower21
#print axioms normalizedCobCleanWordSplitValue_length21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
