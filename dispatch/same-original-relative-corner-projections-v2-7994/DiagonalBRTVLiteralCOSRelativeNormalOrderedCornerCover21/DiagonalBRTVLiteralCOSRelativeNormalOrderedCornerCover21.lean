import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeNormalOrderedCornerProject21
import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeNormalPositiveWordSpan21

/-! The original nonempty words generate no extra ordered-corner directions.
An off block or a mismatch of consecutive endpoints gives zero; otherwise
the original concatenated path reads the same first and last vertex.
This is the positive-word span inclusion in the actual ordinary quotient. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open PointRecovery.Morita PointRecovery.Morita.ShiftRows
open scoped Classical

variable {k : Type} [Field k] {D : Category.{0,0,1} k} {E T : D.Obj}
    (S : ShiftRows D E T) (K : Type) [Field K]

private abbrev relCoverVertex21 (i : Slot.{0}) : RelativeNormalBlockAlgebra21 S K :=
  relativeNormalBlockMk21 S K (bareCobOneBlock21 K [relativeRawUnitLetter21 S i])

private abbrev relCoverWord21 (bs : List (NonemptyBlock21 (relativeRawDegreeIndex21 S))) :
    RelativeNormalBlockAlgebra21 S K :=
  relativeNormalBlockMk21 S K (rawCobBlockWord21 K bs)

private theorem relCoverPath_append21 {i j r : Slot.{0}} {l m : List S.labels.Label}
    (a : S.matrixIncidence.Path i j l) (b : S.matrixIncidence.Path j r m) :
    S.matrixIncidence.Path i r (l ++ m) := by
  induction a with
  | nil => exact b
  | cons hs ht rest ih =>
      exact .cons hs ht (by first | exact ih b | exact ih)

private theorem relCoverWord_cons21 (b : NonemptyBlock21 (relativeRawDegreeIndex21 S))
    (bs : List (NonemptyBlock21 (relativeRawDegreeIndex21 S))) :
    relCoverWord21 S K (b :: bs) = relativeNormalBlockMk21 S K (bareBlock21 K b) * relCoverWord21 S K bs := by
  simp only [relCoverWord21, rawCobBlockWord21, List.map_cons, List.prod_cons, map_mul]

private theorem relCoverWord_single21 (b : NonemptyBlock21 (relativeRawDegreeIndex21 S)) :
    relCoverWord21 S K [b] = relativeNormalBlockMk21 S K (bareBlock21 K b) := by
  simp only [relCoverWord21, rawCobBlockWord21, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, mul_one]

private theorem relCoverWord_ends21 (bs : List (NonemptyBlock21 (relativeRawDegreeIndex21 S)))
    (hb : bs ≠ []) :
    relCoverWord21 S K bs = 0 ∨ ∃ i j,
      S.matrixIncidence.Path i j ((bs.map (relativeOldBlock21 S)).flatten) ∧
      relCoverVertex21 S K i * relCoverWord21 S K bs = relCoverWord21 S K bs ∧
      relCoverWord21 S K bs * relCoverVertex21 S K j = relCoverWord21 S K bs := by
  induction bs with
  | nil => exact (hb rfl).elim
  | cons b bs ih =>
      by_cases hp : ∃ i j, S.matrixIncidence.Path i j (relativeOldBlock21 S b)
      · obtain ⟨i,j,hp⟩ := hp
        have hl := relativeNormalBlockMk_rel21 S K (.left i j b hp)
        have hr := relativeNormalBlockMk_rel21 S K (.right i j b hp)
        rw [map_mul] at hl hr
        by_cases hnil : bs = []
        · subst bs
          right
          refine ⟨i,j,?_,?_,?_⟩
          · change S.matrixIncidence.Path i j (relativeOldBlock21 S b ++ [])
            rwa [List.append_nil]
          · rw [relCoverWord_single21]
            exact hl
          · rw [relCoverWord_single21]
            exact hr
        · rcases ih hnil with hzero | ⟨r,s,ht,htl,htr⟩
          · left
            rw [relCoverWord_cons21, hzero, mul_zero]
          · by_cases hmid : j = r
            · subst r
              right
              refine ⟨i,s,?_,?_,?_⟩
              · simpa only [List.map_cons, List.flatten_cons] using relCoverPath_append21 S hp ht
              · rw [relCoverWord_cons21, ← mul_assoc, hl]
              · rw [relCoverWord_cons21, mul_assoc, htr]
            · left
              have hm : relCoverVertex21 S K j * relCoverVertex21 S K r = 0 := by
                unfold relCoverVertex21
                rw [← map_mul]
                exact (relativeNormalBlockMk_rel21 S K (.orthogonal j r hmid)).trans (map_zero _)
              rw [relCoverWord_cons21]
              calc
                _ = (relativeNormalBlockMk21 S K (bareBlock21 K b) * relCoverVertex21 S K j) *
                    (relCoverVertex21 S K r * relCoverWord21 S K bs) := by rw [hr, htl]
                _ = relativeNormalBlockMk21 S K (bareBlock21 K b) *
                    (relCoverVertex21 S K j * relCoverVertex21 S K r) *
                    relCoverWord21 S K bs := by simp only [mul_assoc]
                _ = 0 := by rw [hm, mul_zero, zero_mul]
      · left
        have hz : relativeNormalBlockMk21 S K (bareBlock21 K b) = 0 :=
          (relativeNormalBlockMk_rel21 S K (.off b hp)).trans (map_zero _)
        rw [relCoverWord_cons21, hz, zero_mul]

theorem relativeNormalOrderedWord_mem_iSup21 (bs : List (NonemptyBlock21 (relativeRawDegreeIndex21 S)))
    (hb : bs ≠ []) :
    relativeNormalBlockMk21 S K (rawCobBlockWord21 K bs) ∈
      (⨆ p : Slot.{0} × Slot.{0}, relativeNormalOrderedCornerRange21 S K p) := by
  change relCoverWord21 S K bs ∈ _
  rcases relCoverWord_ends21 S K bs hb with hzero | ⟨i,j,_,hl,hr⟩
  · rw [hzero]
    exact Submodule.zero_mem _
  · apply le_iSup (relativeNormalOrderedCornerRange21 S K) (i,j)
    refine LinearMap.mem_range.mpr ⟨relCoverWord21 S K bs,?_⟩
    change relCoverVertex21 S K i * relCoverWord21 S K bs * relCoverVertex21 S K j = relCoverWord21 S K bs
    rw [hl, hr]

theorem relativeNormalPositiveWordSpan_le_orderedRanges21 :
    relativeNormalPositiveWordSpan21 S K ≤
      (⨆ p : Slot.{0} × Slot.{0}, relativeNormalOrderedCornerRange21 S K p) := by
  unfold relativeNormalPositiveWordSpan21
  apply Submodule.span_le.mpr
  rintro _ ⟨bs,hb,rfl⟩
  exact relativeNormalOrderedWord_mem_iSup21 S K bs hb

#print axioms relCoverWord_ends21
#print axioms relativeNormalOrderedWord_mem_iSup21
#print axioms relativeNormalPositiveWordSpan_le_orderedRanges21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
