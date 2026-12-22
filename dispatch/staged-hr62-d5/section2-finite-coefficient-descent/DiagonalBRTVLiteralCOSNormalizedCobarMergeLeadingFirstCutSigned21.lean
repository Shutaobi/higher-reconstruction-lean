import HigherReconstruction.DiagonalBRTVLiteralCOSNormalizedCobarMergeLeadingFirstCut21
import HigherReconstruction.DiagonalBRTVLiteralCOSSourceDifferentialSums21
import HigherReconstruction.DiagonalBRTVLiteralCOSNormalizedCobarLengthMonomialProduct21
import HigherReconstruction.BarDesuspension

/-! The actual negative split at the first cut of the merged clean
block restores the original two leading blocks, with the same signed
factor as the first-separator map. The old arbitrary tail is retained. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open BarTriangular BarCoderivation
variable {k : Type} [Field k] {J : ℤ → Type} (u : Sigma J)

theorem normalizedCobMergeLeadingFirstCut_negative21 (a b : CleanBlock21 u) (ha : a.val.val.length = 1) :
    -(projectedCobSplitAt21 (k:=k) u
      ((normalizedCobMergeLeadingClean21 u a b).val.val.take 1,
        (normalizedCobMergeLeadingClean21 u a b).val.val.drop 1)) =
      koszulSign k (normalizedCobCleanBlockDegree21 a) • normalizedCobCleanWord21 k u [a,b] := by
  let c := normalizedCobMergeLeadingClean21 u a b
  let i := normalizedCobMergeLeadingFirstCut21 u a b
  have hv : normalizedCobLocalCleanTake21 u c i = a :=
    normalizedCobMergeLeadingFirstCut_take21 u a b ha
  have hz : normalizedCobLocalCleanDrop21 u c i = b :=
    normalizedCobMergeLeadingFirstCut_drop21 u a b ha
  have he : c.val.val.take (i.val+1) = a.val.val :=
    congrArg (fun v : CleanBlock21 u => v.val.val) hv
  have hg : degree (susp J) (c.val.val.take (i.val+1))+1-1 = degree (susp J) a.val.val := by
    rw [he,add_sub_cancel_right]
  change -(normalizedBlockMk21 (k:=k) u
    (bareCobSplit21 k (c.val.val.take (i.val+1)) (c.val.val.drop (i.val+1)))) = _
  rw [normalizedCobLocalCleanSplit_read21 u c i,hv,hz,hg,← neg_smul,BarDesuspension.neg_sign]

theorem normalizedCobMergeLeadingFirstCut_restore21 (a b : CleanBlock21 u)
    (ha : a.val.val.length = 1) (xs : List (CleanBlock21 u)) :
    koszulSign k (normalizedCobCleanBlockDegree21 a) •
      (-(projectedCobSplitAt21 (k:=k) u
        ((normalizedCobMergeLeadingClean21 u a b).val.val.take 1,
          (normalizedCobMergeLeadingClean21 u a b).val.val.drop 1) *
        normalizedCobCleanWord21 k u xs)) = normalizedCobCleanWord21 k u (a::b::xs) := by
  let e : k := koszulSign k (normalizedCobCleanBlockDegree21 a)
  let t := projectedCobSplitAt21 (k:=k) u
    ((normalizedCobMergeLeadingClean21 u a b).val.val.take 1,
      (normalizedCobMergeLeadingClean21 u a b).val.val.drop 1)
  let x := normalizedCobCleanWord21 k u [a,b]
  let y := normalizedCobCleanWord21 k u xs
  have ht : -t = e • x := normalizedCobMergeLeadingFirstCut_negative21 u a b ha
  change e • (-(t*y)) = normalizedCobCleanWord21 k u (a::b::xs)
  calc
    _ = e • ((-t)*y) := by rw [neg_mul]
    _ = e • (e • (x*y)) := by rw [ht,smul_mul_assoc]
    _ = x*y := BarDesuspension.sign_smul_involutive (normalizedCobCleanBlockDegree21 a) (x*y)
    _ = _ := (normalizedCobCleanWord_append21 u [a,b] xs).symm

#print axioms normalizedCobMergeLeadingFirstCut_negative21
#print axioms normalizedCobMergeLeadingFirstCut_restore21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
