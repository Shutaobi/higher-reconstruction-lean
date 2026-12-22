import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeNormalWordMismatch21

/-! An original nonempty raw word with no composable flattened path
vanishes under the actual μ. The induction either encounters an
off block or a zero tail, or exhibits a mismatched adjacent vertex
between two genuinely composable pieces. There is no corner-cover
or quotient-inverse input. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open PointRecovery.Morita PointRecovery.Morita.ShiftRows
open BarTriangular
variable {k : Type} [Field k] {D : Category.{0,0,1} k} {E T : D.Obj}
    (S : ShiftRows D E T) (K : Type) [Field K]

theorem relativeCOSNormalWord_noPath_zero21
    (bs : List (NonemptyBlock21 (relativeRawDegreeIndex21 S))) (hne : bs ≠ [])
    (hoff : ¬∃ i j, S.matrixIncidence.Path i j ((bs.map (relativeOldBlock21 S)).flatten)) :
    relativeNormalBlockMk21 S K (rawCobBlockWord21 K bs) = 0 := by
  classical
  induction bs with
  | nil => exact (hne rfl).elim
  | cons b bs ih =>
    by_cases hb : ∃ i j, S.matrixIncidence.Path i j (relativeOldBlock21 S b)
    · obtain ⟨i,j,hb⟩ := hb
      by_cases hnil : bs = []
      · subst bs
        refine (hoff ⟨i,j,?_⟩).elim
        change S.matrixIncidence.Path i j (relativeOldBlock21 S b ++ [])
        rwa [List.append_nil]
      · by_cases ht : ∃ r s, S.matrixIncidence.Path r s ((bs.map (relativeOldBlock21 S)).flatten)
        · obtain ⟨r,s,ht⟩ := ht
          have hm : j ≠ r := by
            intro e
            subst r
            apply hoff
            refine ⟨i,s,?_⟩
            simpa only [List.map_cons, List.flatten_cons] using FiniteTw.path_join hb ht
          exact relativeCOSNormalWord_endpointMismatch_zero21 S K b bs hnil hb ht hm
        · rw [relativeCOSNormalWord_cons21 S K b bs, ih hnil ht, mul_zero]
    · have hb0 : relativeNormalBlockMk21 S K (bareBlock21 K b) = 0 :=
        (relativeNormalBlockMk_rel21 S K (.off b hb)).trans (map_zero _)
      rw [relativeCOSNormalWord_cons21 S K b bs, hb0, zero_mul]

#print axioms relativeCOSNormalWord_noPath_zero21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
