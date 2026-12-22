import HigherReconstruction.DiagonalBRTVLiteralCOSNormalizedCobarBlockStarts21

/-! A position missing from the original cumulative starts lies strictly
inside one actual block of the same clean list. Both the prefix read and
the block read are the literal list operations used by the next cut. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
variable {J : ℤ → Type} (u : Sigma J)

def normalizedCobStrictBlockInterior21 (xs : List (CleanBlock21 u))
    (p : ℕ) (i : Fin xs.length) : Prop :=
  (normalizedCobFlatten21 u (xs.take i.val)).length < p ∧
    p < (normalizedCobFlatten21 u (xs.take i.val)).length + (xs.get i).val.val.length

private theorem containingFlatLength_cons21 (b : CleanBlock21 u) (xs : List (CleanBlock21 u)) :
    (normalizedCobFlatten21 u (b::xs)).length =
      b.val.val.length + (normalizedCobFlatten21 u xs).length := by
  change (b.val.val ++ normalizedCobFlatten21 u xs).length = _
  exact List.length_append

private theorem containingBlock_zero21 (b : CleanBlock21 u) (xs : List (CleanBlock21 u)) (p : ℕ) :
    normalizedCobStrictBlockInterior21 u (b::xs) p (0 : Fin (xs.length+1)) ↔
      0 < p ∧ p < b.val.val.length := by
  change (0 < p ∧ p < 0+b.val.val.length) ↔ _
  rw [Nat.zero_add]

private theorem containingBlock_succ21 (b : CleanBlock21 u) (xs : List (CleanBlock21 u))
    (p : ℕ) (i : Fin xs.length) :
    normalizedCobStrictBlockInterior21 u (b::xs) p i.succ ↔
      b.val.val.length < p ∧ normalizedCobStrictBlockInterior21 u xs (p-b.val.val.length) i := by
  unfold normalizedCobStrictBlockInterior21
  change ((normalizedCobFlatten21 u (b::xs.take i.val)).length < p ∧
    p < (normalizedCobFlatten21 u (b::xs.take i.val)).length + (xs.get i).val.val.length) ↔ _
  rw [containingFlatLength_cons21]
  constructor <;> omega

private theorem containingBlock_offsetMem21 (b : CleanBlock21 u) (xs : List (CleanBlock21 u))
    (p : ℕ) (h : p ∈ normalizedCobBlockStarts21 u xs) :
    b.val.val.length+p ∈ normalizedCobBlockStarts21 u (b::xs) := by
  change b.val.val.length+p ∈ 0 ::
    (normalizedCobBlockStarts21 u xs).map (fun n => b.val.val.length+n)
  exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨p,h,rfl⟩)

theorem normalizedCobContainingBlock_existsUnique21 (xs : List (CleanBlock21 u)) {p : ℕ}
    (hp : 0 < p) (hTotal : p < (normalizedCobFlatten21 u xs).length)
    (hMissing : p ∉ normalizedCobBlockStarts21 u xs) :
    ∃! i : Fin xs.length, normalizedCobStrictBlockInterior21 u xs p i := by
  induction xs generalizing p with
  | nil =>
    have h : p < 0 := hTotal
    omega
  | cons b xs ih =>
    by_cases hHead : p < b.val.val.length
    · refine ⟨(0 : Fin (xs.length+1)),(containingBlock_zero21 u b xs p).2 ⟨hp,hHead⟩,?_⟩
      intro i hi
      rcases Fin.eq_zero_or_eq_succ i with h | ⟨j,rfl⟩
      · exact h
      · have h := (containingBlock_succ21 u b xs p j).1 hi
        omega
    · rw [containingFlatLength_cons21] at hTotal
      have hTailPos : 0 < (normalizedCobFlatten21 u xs).length := by omega
      have hZero : 0 ∈ normalizedCobBlockStarts21 u xs := by
        cases xs with
        | nil =>
          have h : 0 < 0 := hTailPos
          exact (Nat.lt_irrefl 0 h).elim
        | cons b' xs' => exact List.mem_cons.mpr (Or.inl rfl)
      have hNe : p ≠ b.val.val.length := by
        intro h
        apply hMissing
        rw [h]
        simpa only [Nat.add_zero] using containingBlock_offsetMem21 u b xs 0 hZero
      have hLower : b.val.val.length < p := by omega
      let q := p-b.val.val.length
      have hPos : 0 < q := by dsimp only [q]; omega
      have hLt : q < (normalizedCobFlatten21 u xs).length := by dsimp only [q]; omega
      have hOffset : b.val.val.length+q = p := by dsimp only [q]; omega
      have hMiss : q ∉ normalizedCobBlockStarts21 u xs := by
        intro h
        exact hMissing (hOffset ▸ containingBlock_offsetMem21 u b xs q h)
      obtain ⟨i,hi,hUnique⟩ := ih (p:=q) hPos hLt hMiss
      refine ⟨i.succ,(containingBlock_succ21 u b xs p i).2 ⟨hLower,hi⟩,?_⟩
      intro j hj
      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j',rfl⟩
      · have h := (containingBlock_zero21 u b xs p).1 hj
        omega
      · have hj' := ((containingBlock_succ21 u b xs p j').1 hj).2
        exact congrArg (fun a : Fin xs.length => a.succ) (hUnique j' hj')

#print axioms normalizedCobContainingBlock_existsUnique21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
