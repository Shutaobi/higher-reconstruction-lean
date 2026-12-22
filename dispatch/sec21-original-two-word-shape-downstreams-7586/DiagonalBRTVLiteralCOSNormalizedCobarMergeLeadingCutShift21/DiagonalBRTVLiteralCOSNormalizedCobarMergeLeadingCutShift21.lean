import HigherReconstruction.DiagonalBRTVLiteralCOSNormalizedCobarMergeLeadingFirstCut21

/-! After the first cut in the original merged clean block, the
remaining proper cut positions are exactly the old proper positions
of the second block, shifted by one. Preserve the literal order and
multiplicity of List.ofFn before taking any signed sum. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
variable {J : ℤ → Type} (u : Sigma J)

def normalizedCobMergeLeadingShiftCut21 (a b : CleanBlock21 u) (j : Fin (b.val.val.length-1)) :
    Fin ((normalizedCobMergeLeadingClean21 u a b).val.val.length-1) :=
  ⟨j.val+1,by
    change j.val+1 < (a.val.val++b.val.val).length-1
    rw [List.length_append]
    have ha := normalizedCobCleanBlock_length_pos21 u a
    have hj := j.isLt
    omega⟩

theorem normalizedCobMergeLeadingShiftCut_take21 (a b : CleanBlock21 u)
    (ha : a.val.val.length = 1) (j : Fin (b.val.val.length-1)) :
    normalizedCobLocalCleanTake21 u (normalizedCobMergeLeadingClean21 u a b)
      (normalizedCobMergeLeadingShiftCut21 u a b j) =
    normalizedCobMergeLeadingClean21 u a (normalizedCobLocalCleanTake21 u b j) := by
  obtain ⟨c,hc⟩ := List.length_eq_one_iff.mp ha
  apply Subtype.ext
  apply Subtype.ext
  change (a.val.val++b.val.val).take (j.val+1+1) = a.val.val++b.val.val.take (j.val+1)
  calc
    _ = ([c]++b.val.val).take (j.val+1+1) :=
      congrArg (fun l : List (Sigma J) => (l++b.val.val).take (j.val+1+1)) hc
    _ = [c]++b.val.val.take (j.val+1) := rfl
    _ = _ := congrArg (fun l : List (Sigma J) => l++b.val.val.take (j.val+1)) hc.symm

theorem normalizedCobMergeLeadingShiftCut_drop21 (a b : CleanBlock21 u)
    (ha : a.val.val.length = 1) (j : Fin (b.val.val.length-1)) :
    normalizedCobLocalCleanDrop21 u (normalizedCobMergeLeadingClean21 u a b)
      (normalizedCobMergeLeadingShiftCut21 u a b j) =
    normalizedCobLocalCleanDrop21 u b j := by
  obtain ⟨c,hc⟩ := List.length_eq_one_iff.mp ha
  apply Subtype.ext
  apply Subtype.ext
  change (a.val.val++b.val.val).drop (j.val+1+1) = b.val.val.drop (j.val+1)
  exact (congrArg (fun l : List (Sigma J) => (l++b.val.val).drop (j.val+1+1)) hc).trans
    (rfl : ([c]++b.val.val).drop (j.val+1+1) = b.val.val.drop (j.val+1))

private theorem ofFn_castArity21 {X : Type} {l n : ℕ} (h : l = n) (f : Fin l → X) :
    List.ofFn f = List.ofFn (fun i : Fin n => f (Fin.cast h.symm i)) := by
  subst n
  rfl

theorem normalizedCobMergeLeadingCuts_ofFn21 {X : Type} (a b : CleanBlock21 u)
    (ha : a.val.val.length = 1)
    (f : Fin ((normalizedCobMergeLeadingClean21 u a b).val.val.length-1) → X) :
    List.ofFn f =
      f (normalizedCobMergeLeadingFirstCut21 u a b) ::
        List.ofFn (fun j : Fin (b.val.val.length-1) => f (normalizedCobMergeLeadingShiftCut21 u a b j)) := by
  have h : (normalizedCobMergeLeadingClean21 u a b).val.val.length-1 = (b.val.val.length-1)+1 := by
    change (a.val.val++b.val.val).length-1 = (b.val.val.length-1)+1
    rw [List.length_append,ha]
    have hb := normalizedCobCleanBlock_length_pos21 u b
    omega
  let g : Fin ((b.val.val.length-1)+1) → X := fun i => f (Fin.cast h.symm i)
  have h0 : g 0 = f (normalizedCobMergeLeadingFirstCut21 u a b) := by
    apply congrArg f
    apply Fin.ext
    simp [normalizedCobMergeLeadingFirstCut21,normalizedCobCleanFirstProperIndex21]
  have hj : (fun j : Fin (b.val.val.length-1) => g j.succ) =
      (fun j => f (normalizedCobMergeLeadingShiftCut21 u a b j)) := by
    funext j
    exact congrArg f (Fin.ext rfl)
  calc
    _ = List.ofFn g := ofFn_castArity21 h f
    _ = g 0 :: List.ofFn (fun j : Fin (b.val.val.length-1) => g j.succ) := List.ofFn_succ
    _ = _ := by rw [h0,hj]

#print axioms normalizedCobMergeLeadingShiftCut_take21
#print axioms normalizedCobMergeLeadingShiftCut_drop21
#print axioms normalizedCobMergeLeadingCuts_ofFn21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
