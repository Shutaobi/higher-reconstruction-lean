import HigherReconstruction.DiagonalBRTVLiteralCOSNormalizedCobarMergeLeadingCutShift21
import HigherReconstruction.BarDesuspension

/-! Opposite signs of the two paths to the same actual shifted
refinement: remove the first separator and split the merged block,
or split the original second block and then remove the first separator. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open BarTriangular BarCoderivation
variable {k : Type} [Field k] {J : ℤ → Type} (u : Sigma J)

theorem normalizedCobMergeLeadingShiftCut_opposite21 (a b : CleanBlock21 u)
    (ha : a.val.val.length = 1) (j : Fin (b.val.val.length-1)) :
    koszulSign k (normalizedCobCleanBlockDegree21 a) *
      (-koszulSign k (degree (susp J) (normalizedCobLocalCleanTake21 u
        (normalizedCobMergeLeadingClean21 u a b) (normalizedCobMergeLeadingShiftCut21 u a b j)).val.val)) =
    -((koszulSign k (normalizedCobCleanBlockDegree21 a) *
        (-koszulSign k (degree (susp J) (normalizedCobLocalCleanTake21 u b j).val.val))) *
      koszulSign k (normalizedCobCleanBlockDegree21 a)) := by
  let v := normalizedCobLocalCleanTake21 u b j
  let A := degree (susp J) a.val.val
  let V := degree (susp J) v.val.val
  have hc : degree (susp J) (normalizedCobMergeLeadingClean21 u a v).val.val = A+V :=
    degree_append (susp J) a.val.val v.val.val
  rw [normalizedCobMergeLeadingShiftCut_take21 u a b ha j]
  change koszulSign k (A+1) *
    (-koszulSign k (degree (susp J) (normalizedCobMergeLeadingClean21 u a v).val.val)) =
    -((koszulSign k (A+1) * (-koszulSign k V)) * koszulSign k (A+1))
  have he : koszulSign k (A+V) = koszulSign k A * koszulSign k V := by rw [koszulSign_add]
  rw [hc,he,← BarDesuspension.neg_sign (k:=k) A]
  ring

#print axioms normalizedCobMergeLeadingShiftCut_opposite21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
