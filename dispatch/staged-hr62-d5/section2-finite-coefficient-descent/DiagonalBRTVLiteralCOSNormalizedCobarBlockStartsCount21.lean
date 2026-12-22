import HigherReconstruction.DiagonalBRTVLiteralCOSNormalizedCobarBlockStarts21

/-! Positive proper starts preceding a real block split: the original
prefix with its last block has one extra zero start and no repeats.
This provides the finite cardinal target for the mask comparison. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
variable {J : ℤ → Type} (u : Sigma J)

theorem normalizedCobBlockStarts_nodup21 (xs : List (CleanBlock21 u)) :
    (normalizedCobBlockStarts21 u xs).Nodup := by
  induction xs with
  | nil => simp [normalizedCobBlockStarts21]
  | cons b xs ih =>
    change (0 :: (normalizedCobBlockStarts21 u xs).map (fun n => b.val.val.length+n)).Nodup
    have hf : Function.Injective (fun n : ℕ => b.val.val.length+n) := by
      intro i j h
      omega
    refine List.nodup_cons.mpr ⟨?_,List.Nodup.map hf ih⟩
    intro h
    obtain ⟨j,_,he⟩ := List.mem_map.mp h
    have hb := normalizedCobCleanBlock_length_pos21 u b
    omega

theorem normalizedCobBlockStarts_prefixZero21 (L : List (CleanBlock21 u)) (b : CleanBlock21 u) :
    0 ∈ normalizedCobBlockStarts21 u (L++[b]) := by
  cases L <;> simp [normalizedCobBlockStarts21]

theorem normalizedCobBlockStarts_positivePrefixCount21 (L : List (CleanBlock21 u)) (b : CleanBlock21 u) :
    ((normalizedCobBlockStarts21 u (L++[b])).toFinset.erase 0).card = L.length := by
  have hz : 0 ∈ (normalizedCobBlockStarts21 u (L++[b])).toFinset :=
    List.mem_toFinset.mpr (normalizedCobBlockStarts_prefixZero21 u L b)
  have he := Finset.card_erase_add_one hz
  rw [List.toFinset_card_of_nodup (normalizedCobBlockStarts_nodup21 u (L++[b])),
    normalizedCobBlockStarts_length21,List.length_append] at he
  exact Nat.add_right_cancel he

theorem normalizedCobBlockStarts_prefix_lt21 (L : List (CleanBlock21 u)) (b v : CleanBlock21 u) {i : ℕ}
    (hi : i ∈ normalizedCobBlockStarts21 u (L++[b])) :
    i < (normalizedCobFlatten21 u L).length+v.val.val.length := by
  have hv := normalizedCobCleanBlock_length_pos21 u v
  have hS : normalizedCobBlockStarts21 u [b] = [0] := rfl
  rw [normalizedCobBlockStarts_append21,hS] at hi
  simp only [List.map_cons,List.map_nil,Nat.add_zero,List.mem_append,List.mem_singleton] at hi
  rcases hi with h | h
  · have ht := normalizedCobBlockStarts_lt21 u h
    omega
  · omega

#print axioms normalizedCobBlockStarts_nodup21
#print axioms normalizedCobBlockStarts_prefixZero21
#print axioms normalizedCobBlockStarts_positivePrefixCount21
#print axioms normalizedCobBlockStarts_prefix_lt21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
