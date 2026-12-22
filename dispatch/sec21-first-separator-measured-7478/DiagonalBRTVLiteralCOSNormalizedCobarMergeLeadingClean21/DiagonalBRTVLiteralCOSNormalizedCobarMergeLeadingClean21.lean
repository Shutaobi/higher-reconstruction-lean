import HigherReconstruction.DiagonalBRTVLiteralCOSNormalizedCobarOriginalPrefix21
import HigherReconstruction.DiagonalBRTVLiteralCOSNormalizedCobarLengthFiltration21

/-! Merging the leading two actual clean blocks preserves the exact
ordered flattened word and lowers the actual cobar degree by one.
There is no replacement indexing set or new cobar algebra. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open BarTriangular
variable {J : ℤ → Type} (u : Sigma J)

def normalizedCobMergeLeadingClean21 (a b : CleanBlock21 u) : CleanBlock21 u := by
  refine ⟨⟨a.val.val ++ b.val.val,?_⟩,?_⟩
  · intro he
    have ha := normalizedCobCleanBlock_length_pos21 u a
    have hl := congrArg List.length he
    simp only [List.length_append,List.length_nil] at hl
    omega
  · intro h
    rcases List.mem_append.mp h with h | h
    · exact a.property h
    · exact b.property h

theorem normalizedCobMergeLeadingClean_flatten21 (a b : CleanBlock21 u) (xs : List (CleanBlock21 u)) :
    normalizedCobFlatten21 u (normalizedCobMergeLeadingClean21 u a b :: xs) =
      normalizedCobFlatten21 u (a::b::xs) := by
  change (a.val.val++b.val.val)++normalizedCobFlatten21 u xs =
    a.val.val++(b.val.val++normalizedCobFlatten21 u xs)
  exact List.append_assoc _ _ _

theorem normalizedCobMergeLeadingClean_length21 (a b : CleanBlock21 u) (xs : List (CleanBlock21 u)) :
    normalizedCobCleanLetterLength21 u (FreeMonoid.ofList (normalizedCobMergeLeadingClean21 u a b::xs)) =
      normalizedCobCleanLetterLength21 u (FreeMonoid.ofList (a::b::xs)) :=
  (normalizedCobFlatten_length21 u (normalizedCobMergeLeadingClean21 u a b::xs)).symm.trans
    ((congrArg List.length (normalizedCobMergeLeadingClean_flatten21 u a b xs)).trans
      (normalizedCobFlatten_length21 u (a::b::xs)))

theorem normalizedCobMergeLeadingClean_degree21 (a b : CleanBlock21 u) (xs : List (CleanBlock21 u)) :
    degree (normalizedCobCleanBlockDegree21 (u:=u)) (normalizedCobMergeLeadingClean21 u a b::xs) + 1 =
      degree (normalizedCobCleanBlockDegree21 (u:=u)) (a::b::xs) := by
  rw [normalizedCobCleanWordDegree_flatten21 u (normalizedCobMergeLeadingClean21 u a b::xs),
    normalizedCobCleanWordDegree_flatten21 u (a::b::xs),normalizedCobMergeLeadingClean_flatten21]
  simp only [List.length_cons,Nat.cast_add,Nat.cast_one] <;> omega

#print axioms normalizedCobMergeLeadingClean_flatten21
#print axioms normalizedCobMergeLeadingClean_length21
#print axioms normalizedCobMergeLeadingClean_degree21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
