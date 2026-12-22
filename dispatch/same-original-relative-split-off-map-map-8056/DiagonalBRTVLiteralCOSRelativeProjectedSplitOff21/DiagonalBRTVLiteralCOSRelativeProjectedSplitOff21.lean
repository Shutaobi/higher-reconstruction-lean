import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeProjectedBlock21
import HigherReconstruction.DiagonalBRTVLiteralCOSRawCobarSplitTensor21
import HigherReconstruction.LOProof

/-! Off-block compatibility for the split part only. If both original
pieces are composable but their concatenation is not, their shared
vertices are distinct; multiplying the same projected blocks gives
zero. The proof keeps the literal raw split list and signed summands. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open PointRecovery.Morita PointRecovery.Morita.ShiftRows
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
open scoped Classical
variable {k : Type} [Field k] {D : Category.{0,0,1} k} {E T : D.Obj}
    (S : ShiftRows D E T) (K : Type) [Field K]

theorem relativeProjectedJ_offAppendMul21 (l r : List (Sigma (relativeRawDegreeIndex21 S)))
    (h : ¬ ∃ i j, S.matrixIncidence.Path i j ((l ++ r).map (relativeRawLabelEquiv21 S).symm)) :
    relativeProjectedJ21 S K l * relativeProjectedJ21 S K r = 0 := by
  by_cases hl : ∃ i j, S.matrixIncidence.Path i j (l.map (relativeRawLabelEquiv21 S).symm)
  · by_cases hr : ∃ i j, S.matrixIncidence.Path i j (r.map (relativeRawLabelEquiv21 S).symm)
    · obtain ⟨i,j,p⟩ := hl
      obtain ⟨x,y,q⟩ := hr
      have hne : j ≠ x := by
        intro e
        subst x
        apply h
        refine ⟨i,y,?_⟩
        rw [List.map_append]
        exact FiniteTw.path_join p q
      calc
        _ = (relativeProjectedJ21 S K l * relativeProjectedVertex21 S K j) *
            (relativeProjectedVertex21 S K x * relativeProjectedJ21 S K r) := by
              rw [relativeProjectedJ_right21 S K p, relativeProjectedJ_left21 S K q]
        _ = relativeProjectedJ21 S K l * ((relativeProjectedVertex21 S K j *
            relativeProjectedVertex21 S K x) * relativeProjectedJ21 S K r) := by simp only [mul_assoc]
        _ = 0 := by rw [relativeProjectedVertex_orthogonal21 S K j x hne, zero_mul, mul_zero]
    · rw [relativeProjectedJ_off21 S K hr, mul_zero]
  · rw [relativeProjectedJ_off21 S K hl, zero_mul]

theorem relativeProjected_splitSummand_off21
    {w l r : List (Sigma (relativeRawDegreeIndex21 S))} (hcut : (l,r) ∈ splits w)
    (h : ¬ ∃ i j, S.matrixIncidence.Path i j (w.map (relativeRawLabelEquiv21 S).symm)) :
    relativeNormalBlockMk21 S K (bareCobSplit21 K l r) = 0 := by
  have hoff : ¬ ∃ i j, S.matrixIncidence.Path i j
      ((l ++ r).map (relativeRawLabelEquiv21 S).symm) := by
    rw [mem_splits.mp hcut]
    exact h
  rw [bareCobSplit21, map_smul, map_mul]
  change koszulSign K (degree (susp (relativeRawDegreeIndex21 S)) l + 1 - 1) •
      (relativeProjectedJ21 S K l * relativeProjectedJ21 S K r) = 0
  rw [relativeProjectedJ_offAppendMul21 S K l r hoff, smul_zero]

theorem relativeProjected_rawSplit_off21 (w : List (Sigma (relativeRawDegreeIndex21 S)))
    (h : ¬ ∃ i j, S.matrixIncidence.Path i j (w.map (relativeRawLabelEquiv21 S).symm)) :
    relativeNormalBlockMk21 S K (rawCobSplitOperator21 K (relativeRawDegreeIndex21 S) (word w)) = 0 := by
  rw [rawCobSplitOperator_word21, map_list_sum, List.map_map]
  apply List.sum_eq_zero
  intro x hx
  rcases List.mem_map.mp hx with ⟨⟨l,r⟩, hc, rfl⟩
  exact relativeProjected_splitSummand_off21 S K hc h

#print axioms relativeProjectedJ_offAppendMul21
#print axioms relativeProjected_splitSummand_off21
#print axioms relativeProjected_rawSplit_off21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
