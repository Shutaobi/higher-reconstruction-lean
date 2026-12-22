import HigherReconstruction.DiagonalBRTVLiteralCOSNormalizedCobarSplitPositionSum21
import HigherReconstruction.DiagonalBRTVLiteralCOSSourceDifferentialSums21

/-! Remove only the empty-prefix and empty-suffix terms from the
complete original projected split sum, after enumerating positions.
Every proper split stays in its literal order, including zero or
coincident evaluations. The true empty block is zero, not the unit. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open BarTriangular BarCoderivation BarMarked
variable {k : Type} [Field k] {J : ℤ → Type} (u : Sigma J)

private theorem splitPositionRoster21 {X : Type} (n : ℕ) (hn : 0 < n) (f : Fin (n+1) → X) :
    List.ofFn f =
      f 0 :: (List.ofFn (fun i : Fin (n-1) => f ⟨i.val+1,by have hi := i.isLt; omega⟩) ++
        [f (Fin.last n)]) := by
  cases n with
  | zero => exact (Nat.not_lt_zero _ hn).elim
  | succ n =>
    calc
      _ = f 0 :: List.ofFn (fun i : Fin (n+1) => f i.succ) := List.ofFn_succ
      _ = f 0 :: (List.ofFn (fun i : Fin n => f i.castSucc.succ) ++ [f (Fin.last n).succ]) :=
        congrArg (List.cons (f 0)) (List.ofFn_succ_last (f:=fun i : Fin (n+1) => f i.succ))
      _ = _ := rfl

private theorem projectedCobOneBlock_emptyForSplit21 :
    projectedCobOneBlock21 (k:=k) u ([] : List (Sigma J)) = 0 := by
  rw [projectedCobOneBlock21,bareCobOneBlock21,dif_pos rfl,map_zero]

theorem projectedCobSplitAt_nilLeft21 (w : List (Sigma J)) :
    projectedCobSplitAt21 (k:=k) u ([],w) = 0 := by
  change normalizedBlockMk21 (k:=k) u (bareCobSplit21 k [] w) = 0
  rw [projectedCobSplit_read21,projectedCobOneBlock_emptyForSplit21,zero_mul,smul_zero]

theorem projectedCobSplitAt_nilRight21 (w : List (Sigma J)) :
    projectedCobSplitAt21 (k:=k) u (w,[]) = 0 := by
  change normalizedBlockMk21 (k:=k) u (bareCobSplit21 k w []) = 0
  rw [projectedCobSplit_read21,projectedCobOneBlock_emptyForSplit21,mul_zero,smul_zero]

theorem projectedCobSplitAt_sumAllPositions21 (w : List (Sigma J)) :
    ((splits w).map (projectedCobSplitAt21 (k:=k) u)).sum =
      (List.ofFn (fun i : Fin (w.length+1) =>
        projectedCobSplitAt21 (k:=k) u (w.take i.val,w.drop i.val))).sum := by
  have hr : normalizedBlockMk21 (k:=k) u (rawCobSplitOperator21 k J (word w)) =
      ((splits w).map (projectedCobSplitAt21 (k:=k) u)).sum := by
    rw [rawCobSplitOperator_word21,map_list_sum,List.map_map]
    rfl
  rw [← hr,normalizedCobSplit_sumByPosition21]
  refine congrArg (fun f : Fin (w.length+1) → NormalizedBlockAlgebra21 k u => (List.ofFn f).sum) ?_
  funext i
  exact (projectedCobSplit_read21 (k:=k) u (w.take i.val) (w.drop i.val)).symm

theorem projectedCobSplitAt_sumProper21 (w : List (Sigma J)) (hw : w ≠ []) :
    ((splits w).map (projectedCobSplitAt21 (k:=k) u)).sum =
      (List.ofFn (fun i : Fin (w.length-1) =>
        projectedCobSplitAt21 (k:=k) u (w.take (i.val+1),w.drop (i.val+1)))).sum := by
  let f : Fin (w.length+1) → NormalizedBlockAlgebra21 k u :=
    fun i => projectedCobSplitAt21 (k:=k) u (w.take i.val,w.drop i.val)
  have h0 : f 0 = 0 := by
    simpa only [f,Fin.val_zero,List.take_zero,List.drop_zero] using
      projectedCobSplitAt_nilLeft21 (k:=k) u w
  have hN : f (Fin.last w.length) = 0 := by
    change projectedCobSplitAt21 (k:=k) u (w.take w.length,w.drop w.length) = 0
    rw [List.take_length,List.drop_length,projectedCobSplitAt_nilRight21]
  have h := congrArg (fun xs : List (NormalizedBlockAlgebra21 k u) => xs.sum)
    (splitPositionRoster21 w.length (List.length_pos_iff.mpr hw) f)
  rw [projectedCobSplitAt_sumAllPositions21]
  simpa only [List.sum_cons,List.sum_append,List.sum_nil,h0,hN,zero_add,add_zero] using h

#print axioms projectedCobSplitAt_nilLeft21
#print axioms projectedCobSplitAt_nilRight21
#print axioms projectedCobSplitAt_sumAllPositions21
#print axioms projectedCobSplitAt_sumProper21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
