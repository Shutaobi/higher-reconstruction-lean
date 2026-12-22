import HigherReconstruction.DiagonalBRTVLiteralCOSNormalizedCobarMergeLeadingClean21
import HigherReconstruction.DiagonalBRTVLiteralCOSNormalizedCobarLocalCleanRefinement21

/-! The proper cut after the first letter of the literal merged clean
block returns exactly the two original blocks when the leading block
has one letter. Rejoining the actual take and drop returns the original
block, with no chosen replacement label. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
variable {J : ℤ → Type} (u : Sigma J)

def normalizedCobCleanFirstProperIndex21 (b : CleanBlock21 u) (hb : 1 < b.val.val.length) :
    Fin (b.val.val.length-1) := ⟨0,by omega⟩

theorem normalizedCobLocalCleanSplit_rejoin21 (b : CleanBlock21 u) (i : Fin (b.val.val.length-1)) :
    normalizedCobMergeLeadingClean21 u (normalizedCobLocalCleanTake21 u b i)
      (normalizedCobLocalCleanDrop21 u b i) = b := by
  apply Subtype.ext
  apply Subtype.ext
  exact normalizedCobLocalCleanSplit_concat21 u b i

def normalizedCobMergeLeadingFirstCut21 (a b : CleanBlock21 u) :
    Fin ((normalizedCobMergeLeadingClean21 u a b).val.val.length-1) :=
  normalizedCobCleanFirstProperIndex21 u (normalizedCobMergeLeadingClean21 u a b) (by
    change 1 < (a.val.val++b.val.val).length
    rw [List.length_append]
    have ha := normalizedCobCleanBlock_length_pos21 u a
    have hb := normalizedCobCleanBlock_length_pos21 u b
    omega)

theorem normalizedCobMergeLeadingFirstCut_take21 (a b : CleanBlock21 u)
    (ha : a.val.val.length = 1) :
    normalizedCobLocalCleanTake21 u (normalizedCobMergeLeadingClean21 u a b)
      (normalizedCobMergeLeadingFirstCut21 u a b) = a := by
  obtain ⟨c,hc⟩ := List.length_eq_one_iff.mp ha
  apply Subtype.ext
  apply Subtype.ext
  change (a.val.val++b.val.val).take 1 = a.val.val
  exact ((congrArg (fun l : List (Sigma J) => (l ++ b.val.val).take 1) hc).trans
    (rfl : ([c] ++ b.val.val).take 1 = [c])).trans hc.symm

theorem normalizedCobMergeLeadingFirstCut_drop21 (a b : CleanBlock21 u)
    (ha : a.val.val.length = 1) :
    normalizedCobLocalCleanDrop21 u (normalizedCobMergeLeadingClean21 u a b)
      (normalizedCobMergeLeadingFirstCut21 u a b) = b := by
  obtain ⟨c,hc⟩ := List.length_eq_one_iff.mp ha
  apply Subtype.ext
  apply Subtype.ext
  change (a.val.val++b.val.val).drop 1 = b.val.val
  exact (congrArg (fun l : List (Sigma J) => (l ++ b.val.val).drop 1) hc).trans
    (rfl : ([c] ++ b.val.val).drop 1 = b.val.val)

#print axioms normalizedCobLocalCleanSplit_rejoin21
#print axioms normalizedCobMergeLeadingFirstCut_take21
#print axioms normalizedCobMergeLeadingFirstCut_drop21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
