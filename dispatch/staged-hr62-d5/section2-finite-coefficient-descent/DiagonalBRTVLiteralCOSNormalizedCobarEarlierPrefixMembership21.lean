import HigherReconstruction.DiagonalBRTVLiteralCOSNormalizedCobarEncodedRefinement21
import HigherReconstruction.DiagonalBRTVLiteralCOSNormalizedCobarBlockStartsCount21

/-! Earlier positions of the original mask are precisely the positive
cumulative starts of the real block prefix ending at the block to be
split. Every suffix start is beyond the new interior position. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
variable {J : ℤ → Type} (u : Sigma J)

theorem normalizedCobBlockStarts_prefixBlock21 (L : List (CleanBlock21 u)) (b : CleanBlock21 u) :
    normalizedCobBlockStarts21 u (L++[b]) =
      normalizedCobBlockStarts21 u L ++ [(normalizedCobFlatten21 u L).length] :=
  normalizedCobBlockStarts_append21 u L [b]

theorem normalizedCobEncodedEarlierPrefix_mem21 (L R : List (CleanBlock21 u)) (b v z : CleanBlock21 u)
    (hb : b.val.val = v.val.val++z.val.val)
    (j : NormalizedCobInterior21 (normalizedCobFlatten21 u (L++[b]++R))) :
    j ∈ (normalizedCobEncodedMaskAt21 u (normalizedCobFlatten21 u (L++[b]++R)) (L++[b]++R)).filter
        (fun i => i < normalizedCobRefinementIndex21 u L R b v z hb) ↔
      j.val+1 ∈ normalizedCobBlockStarts21 u (L++[b]) := by
  have hI := normalizedCobRefinementIndex_read21 u L R b v z hb
  simp only [Finset.mem_filter,normalizedCobEncodedMaskAt_mem21]
  constructor
  · rintro ⟨hj,hlt⟩
    have hj' : j.val < (normalizedCobRefinementIndex21 u L R b v z hb).val := hlt
    rw [normalizedCobBlockStarts_atBlock21 u L R b] at hj
    rw [normalizedCobBlockStarts_prefixBlock21 u L b]
    rcases List.mem_append.mp hj with hL | hR
    · exact List.mem_append.mpr (Or.inl hL)
    · rcases List.mem_cons.mp hR with hB | hT
      · exact List.mem_append.mpr (Or.inr (List.mem_singleton.mpr hB))
      · obtain ⟨n,_,he⟩ := List.mem_map.mp hT
        have he' : (normalizedCobFlatten21 u L).length+b.val.val.length+n = j.val+1 := he
        have hz := normalizedCobCleanBlock_length_pos21 u z
        have hb' : b.val.val.length = v.val.val.length+z.val.val.length :=
          (congrArg List.length hb).trans (List.length_append _ _)
        omega
  · intro hj
    refine ⟨?_,?_⟩
    · rw [normalizedCobBlockStarts_prefixBlock21 u L b] at hj
      rw [normalizedCobBlockStarts_atBlock21 u L R b]
      rcases List.mem_append.mp hj with hL | hB
      · exact List.mem_append.mpr (Or.inl hL)
      · exact List.mem_append.mpr (Or.inr (List.mem_cons.mpr (Or.inl (List.mem_singleton.mp hB))))
    · have hlt := normalizedCobBlockStarts_prefix_lt21 u L b v hj
      change j.val < (normalizedCobRefinementIndex21 u L R b v z hb).val
      omega

#print axioms normalizedCobBlockStarts_prefixBlock21
#print axioms normalizedCobEncodedEarlierPrefix_mem21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
