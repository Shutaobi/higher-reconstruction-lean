import HigherReconstruction.DiagonalBRTVLiteralCOSNormalizedCobarSplitProperPositions21
import HigherReconstruction.DiagonalBRTVLiteralCOSNormalizedCobarLocalCleanRefinement21
import HigherReconstruction.BarDesuspension

/-! The full negative original projected split sum on one clean block
is the ordered proper-cut list of the actual two-block clean words.
Each term has its native suspended sign, now including the minus sign
from the cobar differential. There are no new or discarded proper sites. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open BarTriangular BarCoderivation BarMarked
variable {k : Type} [Field k] {J : ℤ → Type} (u : Sigma J)

theorem normalizedCobCleanSplitSum_singletonZero21 (b : CleanBlock21 u) (hb : b.val.val.length = 1) :
    ((splits b.val.val).map (projectedCobSplitAt21 (k:=k) u)).sum = 0 := by
  obtain ⟨a,ha⟩ := List.length_eq_one_iff.mp hb
  rw [ha]
  change projectedCobSplitAt21 (k:=k) u ([],[a]) +
    (projectedCobSplitAt21 (k:=k) u ([a],[]) + 0) = 0
  rw [projectedCobSplitAt_nilLeft21,projectedCobSplitAt_nilRight21,add_zero,add_zero]

theorem normalizedCobCleanSplitSum_negativeProper21 (b : CleanBlock21 u) :
    -((splits b.val.val).map (projectedCobSplitAt21 (k:=k) u)).sum =
      (List.ofFn (fun i : Fin (b.val.val.length-1) =>
        koszulSign k (normalizedCobCleanBlockDegree21 (normalizedCobLocalCleanTake21 u b i)) •
          normalizedCobCleanWord21 k u [normalizedCobLocalCleanTake21 u b i,
            normalizedCobLocalCleanDrop21 u b i])).sum := by
  let Q := NormalizedBlockAlgebra21 k u
  let f : Fin (b.val.val.length-1) → Q := fun i =>
    projectedCobSplitAt21 (k:=k) u (b.val.val.take (i.val+1),b.val.val.drop (i.val+1))
  let N : Q →ₗ[k] Q := -LinearMap.id
  calc
    _ = - (List.ofFn f).sum :=
      congrArg (fun x : Q => -x) (projectedCobSplitAt_sumProper21 u b.val.val b.val.property)
    _ = ((List.ofFn f).map N).sum := map_list_sum N (List.ofFn f)
    _ = _ := by
      rw [List.map_ofFn]
      refine congrArg (fun g : Fin (b.val.val.length-1) → Q => (List.ofFn g).sum) ?_
      funext i
      change -(normalizedBlockMk21 (k:=k) u
        (bareCobSplit21 k (b.val.val.take (i.val+1)) (b.val.val.drop (i.val+1)))) = _
      rw [normalizedCobLocalCleanSplit_read21 u b i]
      let d : ℤ := degree (susp J) (b.val.val.take (i.val+1))
      let w : Q := normalizedCobCleanWord21 k u
        [normalizedCobLocalCleanTake21 u b i,normalizedCobLocalCleanDrop21 u b i]
      have hs : -koszulSign k (d+1-1) = koszulSign k (d+1) :=
        (congrArg (fun z : ℤ => -koszulSign k z) (add_sub_cancel_right d 1)).trans
          (BarDesuspension.neg_sign (k:=k) d)
      exact (neg_smul (koszulSign k (d+1-1)) w).symm.trans
        (congrArg (fun r : k => r • w) hs)

#print axioms normalizedCobCleanSplitSum_singletonZero21
#print axioms normalizedCobCleanSplitSum_negativeProper21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
