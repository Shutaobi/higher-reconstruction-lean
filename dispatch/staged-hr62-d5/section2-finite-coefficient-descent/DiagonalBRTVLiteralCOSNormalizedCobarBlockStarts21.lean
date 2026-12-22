import HigherReconstruction.DiagonalBRTVLiteralCOSNormalizedCobarOriginalPrefix21

/-! Cumulative starts of the actual ordered clean blocks. Start zero
is retained here; the interior mask will only see positive starts.
Replacing one genuine block by its two nonempty subblocks introduces
exactly its internal start and preserves every following offset. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
variable {J : ℤ → Type} (u : Sigma J)

def normalizedCobBlockStarts21 (u : Sigma J) : List (CleanBlock21 u) → List ℕ
  | [] => []
  | b::xs => 0 :: (normalizedCobBlockStarts21 u xs).map (fun n => b.val.val.length+n)

theorem normalizedCobBlockStarts_length21 (xs : List (CleanBlock21 u)) :
    (normalizedCobBlockStarts21 u xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons b xs ih => simp [normalizedCobBlockStarts21,ih]

theorem normalizedCobBlockStarts_lt21 {xs : List (CleanBlock21 u)} {i : ℕ}
    (hi : i ∈ normalizedCobBlockStarts21 u xs) : i < (normalizedCobFlatten21 u xs).length := by
  induction xs generalizing i with
  | nil => exact False.elim (List.not_mem_nil hi)
  | cons b xs ih =>
    change i ∈ 0 :: (normalizedCobBlockStarts21 u xs).map (fun n => b.val.val.length+n) at hi
    change i < (b.val.val ++ normalizedCobFlatten21 u xs).length
    rw [List.length_append]
    rcases List.mem_cons.mp hi with h | h
    · subst i
      have hb := normalizedCobCleanBlock_length_pos21 u b
      omega
    · obtain ⟨j,hj,he⟩ := List.mem_map.mp h
      have hj' := ih hj
      omega

theorem normalizedCobBlockStarts_append21 (L R : List (CleanBlock21 u)) :
    normalizedCobBlockStarts21 u (L++R) =
      normalizedCobBlockStarts21 u L ++
        (normalizedCobBlockStarts21 u R).map (fun n => (normalizedCobFlatten21 u L).length+n) := by
  induction L with
  | nil =>
    change normalizedCobBlockStarts21 u R = (normalizedCobBlockStarts21 u R).map (fun n => 0+n)
    simp
  | cons b L ih =>
    change 0 :: (normalizedCobBlockStarts21 u (L++R)).map (fun n => b.val.val.length+n) =
      (0 :: (normalizedCobBlockStarts21 u L).map (fun n => b.val.val.length+n)) ++
        (normalizedCobBlockStarts21 u R).map (fun n => (b.val.val++normalizedCobFlatten21 u L).length+n)
    rw [ih]
    simp only [List.map_append,List.map_map,List.cons_append,List.length_append,Function.comp_apply,Nat.add_assoc]

theorem normalizedCobBlockStarts_atBlock21 (L R : List (CleanBlock21 u)) (b : CleanBlock21 u) :
    normalizedCobBlockStarts21 u (L++[b]++R) =
      normalizedCobBlockStarts21 u L ++
        ((normalizedCobFlatten21 u L).length ::
          (normalizedCobBlockStarts21 u R).map
            (fun n => (normalizedCobFlatten21 u L).length+b.val.val.length+n)) := by
  rw [List.append_assoc]
  change normalizedCobBlockStarts21 u (L ++ b::R) = _
  rw [normalizedCobBlockStarts_append21]
  simp only [normalizedCobBlockStarts21,List.map_cons,List.map_map,Nat.add_zero,Function.comp_apply,Nat.add_assoc]

theorem normalizedCobBlockStarts_atRefinement21 (L R : List (CleanBlock21 u)) (b v z : CleanBlock21 u)
    (hb : b.val.val = v.val.val++z.val.val) :
    normalizedCobBlockStarts21 u (L++[v,z]++R) =
      normalizedCobBlockStarts21 u L ++
        ((normalizedCobFlatten21 u L).length ::
          ((normalizedCobFlatten21 u L).length+v.val.val.length) ::
          (normalizedCobBlockStarts21 u R).map
            (fun n => (normalizedCobFlatten21 u L).length+b.val.val.length+n)) := by
  rw [List.append_assoc]
  change normalizedCobBlockStarts21 u (L ++ v::z::R) = _
  rw [normalizedCobBlockStarts_append21]
  have hb' : b.val.val.length = v.val.val.length+z.val.val.length :=
    (congrArg List.length hb).trans (List.length_append _ _)
  simp only [normalizedCobBlockStarts21,List.map_cons,List.map_map,Nat.add_zero,Function.comp_apply,hb',Nat.add_assoc]

#print axioms normalizedCobBlockStarts_length21
#print axioms normalizedCobBlockStarts_lt21
#print axioms normalizedCobBlockStarts_append21
#print axioms normalizedCobBlockStarts_atBlock21
#print axioms normalizedCobBlockStarts_atRefinement21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
