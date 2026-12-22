import HigherReconstruction.DiagonalBRTVLiteralCOSRawCobarSplitTensor21
import HigherReconstruction.DiagonalBRTVLiteralCOSSourceBoundaryCancel21

/-! Reindex the actual native suspended split sum by the position in
the original list. This keeps both zero endpoints. Proper interior
positions can then be offset by preceding clean blocks. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open BarTriangular BarCoderivation BarMarked
variable {k : Type} [Field k] {J : ℤ → Type} (u : Sigma J)

private theorem splitsOfFn21 {A : Type*} (w : List A) :
    splits w = List.ofFn (fun i : Fin (w.length+1) => (w.take i.val,w.drop i.val)) := by
  induction w with
  | nil => simp [splits,List.ofFn_succ]
  | cons a w ih =>
    calc
      splits (a::w) = ([],a::w) :: (splits w).map (fun p => (a::p.1,p.2)) := rfl
      _ = ([],a::w) :: List.ofFn (fun i : Fin (w.length+1) =>
          (a::w.take i.val,w.drop i.val)) := by
          rw [ih,List.map_ofFn]
          rfl
      _ = _ := (List.ofFn_succ (f := fun i : Fin ((a::w).length+1) =>
        ((a::w).take i.val,(a::w).drop i.val))).symm

theorem normalizedCobSplit_sumByPosition21 (w : List (Sigma J)) :
    normalizedBlockMk21 (k:=k) u (rawCobSplitOperator21 k J (word w)) =
      (List.ofFn (fun i : Fin (w.length+1) =>
        koszulSign k (degree (susp J) (w.take i.val)+1-1) •
          (projectedCobOneBlock21 (k:=k) u (w.take i.val) *
            projectedCobOneBlock21 (k:=k) u (w.drop i.val)))).sum := by
  simp only [rawCobSplitOperator_word21,map_list_sum,splitsOfFn21,List.map_ofFn]
  refine congrArg (fun f : Fin (w.length+1) → NormalizedBlockAlgebra21 k u => (List.ofFn f).sum) ?_
  funext i
  exact projectedCobSplit_read21 (k:=k) u (w.take i.val) (w.drop i.val)

#print axioms normalizedCobSplit_sumByPosition21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
