import HigherReconstruction.DiagonalBRTVLiteralCOSNormalizedCobarBlockStarts21
import HigherReconstruction.DiagonalBRTVLiteralCOSNormalizedCobarSeparatorMask21

/-! Encode the actual ordered clean blocks by their positive interior
starts in the same original flattened word. A genuine split adds its
one new interior position and preserves all other positions. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
variable {J : ℤ → Type} (u : Sigma J)

def normalizedCobEncodedMaskAt21 (w : List (Sigma J)) (xs : List (CleanBlock21 u)) : NormalizedCobCutMask21 w :=
  Finset.univ.filter (fun i : NormalizedCobInterior21 w => i.val+1 ∈ normalizedCobBlockStarts21 u xs)

theorem normalizedCobEncodedMaskAt_mem21 {w : List (Sigma J)} (xs : List (CleanBlock21 u))
    (i : NormalizedCobInterior21 w) :
    i ∈ normalizedCobEncodedMaskAt21 u w xs ↔ i.val+1 ∈ normalizedCobBlockStarts21 u xs := by
  simp [normalizedCobEncodedMaskAt21]

def normalizedCobRefinementIndex21 (L R : List (CleanBlock21 u)) (b v z : CleanBlock21 u)
    (hb : b.val.val = v.val.val++z.val.val) :
    NormalizedCobInterior21 (normalizedCobFlatten21 u (L++[b]++R)) :=
  ⟨(normalizedCobFlatten21 u L).length+v.val.val.length-1, by
    have h := normalizedCobFlatten_interiorAtRefinement21 u L R b v.val.val z.val.val hb
      v.val.property z.val.property
    omega⟩

theorem normalizedCobRefinementIndex_read21 (L R : List (CleanBlock21 u)) (b v z : CleanBlock21 u)
    (hb : b.val.val = v.val.val++z.val.val) :
    (normalizedCobRefinementIndex21 u L R b v z hb).val+1 =
      (normalizedCobFlatten21 u L).length+v.val.val.length := by
  have h := normalizedCobFlatten_interiorAtRefinement21 u L R b v.val.val z.val.val hb
    v.val.property z.val.property
  change (normalizedCobFlatten21 u L).length+v.val.val.length-1+1 = _
  omega

theorem normalizedCobEncodedRefinement_insert21 (L R : List (CleanBlock21 u)) (b v z : CleanBlock21 u)
    (hb : b.val.val = v.val.val++z.val.val) :
    normalizedCobEncodedMaskAt21 u (normalizedCobFlatten21 u (L++[b]++R)) (L++[v,z]++R) =
      insert (normalizedCobRefinementIndex21 u L R b v z hb)
        (normalizedCobEncodedMaskAt21 u (normalizedCobFlatten21 u (L++[b]++R)) (L++[b]++R)) := by
  ext j
  have hI := normalizedCobRefinementIndex_read21 u L R b v z hb
  have hE : j = normalizedCobRefinementIndex21 u L R b v z hb ↔
      j.val+1 = (normalizedCobFlatten21 u L).length+v.val.val.length := by
    constructor
    · intro h
      exact (congrArg (fun i : NormalizedCobInterior21 (normalizedCobFlatten21 u (L++[b]++R)) =>
        i.val+1) h).trans hI
    · intro h
      apply Fin.ext
      omega
  simp only [Finset.mem_insert,normalizedCobEncodedMaskAt_mem21,
    normalizedCobBlockStarts_atBlock21 u L R b,normalizedCobBlockStarts_atRefinement21 u L R b v z hb,
    List.mem_append,List.mem_cons,hE]
  tauto

theorem normalizedCobEncodedRefinement_fresh21 (L R : List (CleanBlock21 u)) (b v z : CleanBlock21 u)
    (hb : b.val.val = v.val.val++z.val.val) :
    normalizedCobRefinementIndex21 u L R b v z hb ∉
      normalizedCobEncodedMaskAt21 u (normalizedCobFlatten21 u (L++[b]++R)) (L++[b]++R) := by
  intro h
  have hm := (normalizedCobEncodedMaskAt_mem21 u (L++[b]++R)
    (normalizedCobRefinementIndex21 u L R b v z hb)).mp h
  rw [normalizedCobRefinementIndex_read21,normalizedCobBlockStarts_atBlock21] at hm
  have hv := normalizedCobCleanBlock_length_pos21 u v
  have hz := normalizedCobCleanBlock_length_pos21 u z
  have hb' : b.val.val.length = v.val.val.length+z.val.val.length :=
    (congrArg List.length hb).trans (List.length_append _ _)
  rcases List.mem_append.mp hm with h | h
  · have ht := normalizedCobBlockStarts_lt21 u h
    omega
  · rcases List.mem_cons.mp h with h | h
    · omega
    · obtain ⟨j,_,he⟩ := List.mem_map.mp h
      omega

#print axioms normalizedCobEncodedMaskAt_mem21
#print axioms normalizedCobRefinementIndex_read21
#print axioms normalizedCobEncodedRefinement_insert21
#print axioms normalizedCobEncodedRefinement_fresh21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
