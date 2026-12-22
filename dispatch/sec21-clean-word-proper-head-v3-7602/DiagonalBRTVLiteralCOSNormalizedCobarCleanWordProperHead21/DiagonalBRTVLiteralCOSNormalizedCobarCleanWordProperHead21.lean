import HigherReconstruction.DiagonalBRTVLiteralCOSNormalizedCobarCleanProperSplitSum21
import HigherReconstruction.DiagonalBRTVLiteralCOSNormalizedCobarCleanWordTopRecurrence21
import HigherReconstruction.DiagonalBRTVLiteralCOSNormalizedCobarLengthMonomialProduct21

/-! Substitute the complete proper split sum into the existing signed
recurrence on the native normalized algebra. The same ordered tail
is multiplied onto each actual head refinement. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open BarTriangular BarCoderivation
variable {k : Type} [Field k] {J : ℤ → Type} (u : Sigma J)

private theorem lengthSplitList_mulRight21 (xs : List (NormalizedBlockAlgebra21 k u))
    (y : NormalizedBlockAlgebra21 k u) : xs.sum*y = (xs.map (fun x => x*y)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.sum_cons,List.map_cons,add_mul,ih]

theorem normalizedCobCleanWordSplitValue_properHead21 (b : CleanBlock21 u) (xs : List (CleanBlock21 u)) :
    normalizedCobCleanWordSplitValue21 k u (b::xs) =
      (List.ofFn (fun i : Fin (b.val.val.length-1) =>
        koszulSign k (normalizedCobCleanBlockDegree21 (normalizedCobLocalCleanTake21 u b i)) •
          normalizedCobCleanWord21 k u (normalizedCobLocalCleanTake21 u b i ::
            normalizedCobLocalCleanDrop21 u b i :: xs))).sum +
      DiagonalWeights.twist (normalizedCobCleanBlockDegree21 b)
        (normalizedBlock21 (k:=k) u b.val * normalizedCobCleanWordSplitValue21 k u xs) := by
  rw [normalizedCobCleanWordSplitValue_cons21]
  refine congrArg (fun y : NormalizedBlockAlgebra21 k u => y +
    DiagonalWeights.twist (normalizedCobCleanBlockDegree21 b)
      (normalizedBlock21 (k:=k) u b.val * normalizedCobCleanWordSplitValue21 k u xs)) ?_
  let Q := NormalizedBlockAlgebra21 k u
  let s : Q := ((splits b.val.val).map (projectedCobSplitAt21 (k:=k) u)).sum
  let p : Q := normalizedCobCleanWord21 k u xs
  let F : Fin (b.val.val.length-1) → Q := fun i =>
    koszulSign k (normalizedCobCleanBlockDegree21 (normalizedCobLocalCleanTake21 u b i)) •
      normalizedCobCleanWord21 k u [normalizedCobLocalCleanTake21 u b i,
        normalizedCobLocalCleanDrop21 u b i]
  calc
    -(s*p) = (-s)*p := (neg_mul s p).symm
    _ = (List.ofFn F).sum*p :=
      congrArg (fun x : Q => x*p) (normalizedCobCleanSplitSum_negativeProper21 u b)
    _ = ((List.ofFn F).map (fun x : Q => x*p)).sum :=
      lengthSplitList_mulRight21 u (List.ofFn F) p
    _ = _ := by
      rw [List.map_ofFn]
      refine congrArg (fun f : Fin (b.val.val.length-1) → Q => (List.ofFn f).sum) ?_
      funext i
      let v := normalizedCobLocalCleanTake21 u b i
      let z := normalizedCobLocalCleanDrop21 u b i
      change (koszulSign k (normalizedCobCleanBlockDegree21 v) • normalizedCobCleanWord21 k u [v,z]) *
        normalizedCobCleanWord21 k u xs =
        koszulSign k (normalizedCobCleanBlockDegree21 v) • normalizedCobCleanWord21 k u (v::z::xs)
      rw [smul_mul_assoc,← normalizedCobCleanWord_append21 u [v,z] xs]
      simp only [List.cons_append,List.nil_append]

theorem normalizedCobCleanWordSplitValue_singletonHead21 (b : CleanBlock21 u) (hb : b.val.val.length = 1)
    (xs : List (CleanBlock21 u)) :
    normalizedCobCleanWordSplitValue21 k u (b::xs) =
      DiagonalWeights.twist (normalizedCobCleanBlockDegree21 b)
        (normalizedBlock21 (k:=k) u b.val * normalizedCobCleanWordSplitValue21 k u xs) := by
  rw [normalizedCobCleanWordSplitValue_cons21,normalizedCobCleanSplitSum_singletonZero21 u b hb,
    zero_mul,neg_zero,zero_add]

#print axioms normalizedCobCleanWordSplitValue_properHead21
#print axioms normalizedCobCleanWordSplitValue_singletonHead21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
