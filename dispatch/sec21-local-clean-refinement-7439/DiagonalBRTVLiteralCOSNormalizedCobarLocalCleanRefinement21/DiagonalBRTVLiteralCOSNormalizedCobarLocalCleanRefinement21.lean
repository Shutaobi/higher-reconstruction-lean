import HigherReconstruction.DiagonalBRTVLiteralCOSNormalizedCobarCleanWordGrade21
import HigherReconstruction.DiagonalBRTVLiteralCOSSourceBoundaryCancel21

/-! One proper position in the original clean block produces exactly
the two original nonempty clean take/drop blocks. Its signed split
has the literal recorded clean-word value. No separator mask is used. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open BarTriangular BarCoderivation
variable {J : ℤ → Type} (u : Sigma J)

private theorem localCleanCut_lt21 (b : CleanBlock21 u) (i : Fin (b.val.val.length-1)) :
    i.val+1 < b.val.val.length := by
  have hi := i.isLt
  omega

def normalizedCobLocalCleanTake21 (b : CleanBlock21 u) (i : Fin (b.val.val.length-1)) :
    CleanBlock21 u := by
  refine ⟨⟨b.val.val.take (i.val+1),?_⟩,?_⟩
  · intro h
    rcases List.take_eq_nil_iff.mp h with h | h
    · omega
    · exact b.val.property h
  · intro h
    exact b.property ((List.take_sublist _ _).subset h)

def normalizedCobLocalCleanDrop21 (b : CleanBlock21 u) (i : Fin (b.val.val.length-1)) :
    CleanBlock21 u := by
  refine ⟨⟨b.val.val.drop (i.val+1),?_⟩,?_⟩
  · intro h
    exact (not_le_of_gt (localCleanCut_lt21 u b i)) (List.drop_eq_nil_iff.mp h)
  · intro h
    exact b.property ((List.drop_sublist _ _).subset h)

theorem normalizedCobLocalCleanTake_length21 (b : CleanBlock21 u) (i : Fin (b.val.val.length-1)) :
    (normalizedCobLocalCleanTake21 u b i).val.val.length = i.val+1 :=
  List.length_take_of_le (Nat.le_of_lt (localCleanCut_lt21 u b i))

theorem normalizedCobLocalCleanSplit_concat21 (b : CleanBlock21 u) (i : Fin (b.val.val.length-1)) :
    (normalizedCobLocalCleanTake21 u b i).val.val ++
      (normalizedCobLocalCleanDrop21 u b i).val.val = b.val.val :=
  List.take_append_drop (i.val+1) b.val.val

theorem normalizedCobLocalCleanSplit_mem21 (b : CleanBlock21 u) (i : Fin (b.val.val.length-1)) :
    ((normalizedCobLocalCleanTake21 u b i).val.val,(normalizedCobLocalCleanDrop21 u b i).val.val) ∈
      splits b.val.val :=
  mem_splits.mpr (normalizedCobLocalCleanSplit_concat21 u b i)

variable {k : Type} [Field k]

theorem normalizedCobLocalCleanSplit_read21 (b : CleanBlock21 u) (i : Fin (b.val.val.length-1)) :
    normalizedBlockMk21 (k:=k) u (bareCobSplit21 k
      (b.val.val.take (i.val+1)) (b.val.val.drop (i.val+1))) =
      koszulSign k (degree (susp J) (b.val.val.take (i.val+1))+1-1) •
        normalizedCobCleanWord21 k u
          [normalizedCobLocalCleanTake21 u b i,normalizedCobLocalCleanDrop21 u b i] := by
  let v := normalizedCobLocalCleanTake21 u b i
  let z := normalizedCobLocalCleanDrop21 u b i
  change normalizedBlockMk21 (k:=k) u (bareCobSplit21 k v.val.val z.val.val) =
    koszulSign k (degree (susp J) v.val.val+1-1) • normalizedCobCleanWord21 k u [v,z]
  rw [projectedCobSplit_read21,projectedCobOneBlock_nonempty21 u _ v.val.property,
    projectedCobOneBlock_nonempty21 u _ z.val.property]
  change _ = _ • (normalizedBlock21 (k:=k) u v.val * (normalizedBlock21 (k:=k) u z.val * 1))
  rw [mul_one]

#print axioms normalizedCobLocalCleanTake_length21
#print axioms normalizedCobLocalCleanSplit_concat21
#print axioms normalizedCobLocalCleanSplit_mem21
#print axioms normalizedCobLocalCleanSplit_read21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
