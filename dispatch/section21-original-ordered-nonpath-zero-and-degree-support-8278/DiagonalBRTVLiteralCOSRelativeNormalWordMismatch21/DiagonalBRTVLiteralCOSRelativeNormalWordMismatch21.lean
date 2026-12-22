import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeOrderedPositiveReadBack21

/-! A misplaced seam in the actual μ image of a nonempty word.
The given head and tail paths yield the two literal adjacent vertex
factors. Distinct factors multiply to zero in the existing quotient. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open PointRecovery.Morita PointRecovery.Morita.ShiftRows
open BarTriangular
variable {k : Type} [Field k] {D : Category.{0,0,1} k} {E T : D.Obj}
    (S : ShiftRows D E T) (K : Type) [Field K]

theorem relativeCOSNormalWord_cons21
    (b : NonemptyBlock21 (relativeRawDegreeIndex21 S))
    (bs : List (NonemptyBlock21 (relativeRawDegreeIndex21 S))) :
    relativeNormalBlockMk21 S K (rawCobBlockWord21 K (b :: bs)) =
      relativeNormalBlockMk21 S K (bareBlock21 K b) *
        relativeNormalBlockMk21 S K (rawCobBlockWord21 K bs) := by
  simp only [rawCobBlockWord21, List.map_cons, List.prod_cons, map_mul]

theorem relativeCOSNormalWord_endpointMismatch_zero21 {i j r s : Slot.{0}}
    (b : NonemptyBlock21 (relativeRawDegreeIndex21 S))
    (bs : List (NonemptyBlock21 (relativeRawDegreeIndex21 S))) (hne : bs ≠ [])
    (hb : S.matrixIncidence.Path i j (relativeOldBlock21 S b))
    (ht : S.matrixIncidence.Path r s ((bs.map (relativeOldBlock21 S)).flatten))
    (hm : j ≠ r) :
    relativeNormalBlockMk21 S K (rawCobBlockWord21 K (b :: bs)) = 0 := by
  let B := relativeNormalBlockMk21 S K (bareBlock21 K b)
  let T := relativeNormalBlockMk21 S K (rawCobBlockWord21 K bs)
  let V := relativeProjectedVertex21 S K
  have hbC : B ∈ relativeProjectedCorner21 S K i j := by
    have h := relativeProjectedJ_corner21 S K (w:=b.val) hb
    rw [relativeProjectedJ_nonempty21 S K b.property] at h
    exact h
  have htC : T ∈ relativeProjectedCorner21 S K r s :=
    relativeCOSPositiveWord_inCorner21 S K bs hne ht
  have hbR : B * V j = B := ((relativeProjectedCorner_mem21 S K i j B).1 hbC).2
  have htL : V r * T = T := ((relativeProjectedCorner_mem21 S K r s T).1 htC).1
  have hz : V j * V r = 0 := relativeProjectedVertex_orthogonal21 S K j r hm
  rw [relativeCOSNormalWord_cons21 S K b bs]
  calc
    B * T = (B * V j) * (V r * T) := by rw [hbR, htL]
    _ = B * (V j * V r) * T := by simp only [mul_assoc]
    _ = 0 := by rw [hz, mul_zero, zero_mul]

#print axioms relativeCOSNormalWord_cons21
#print axioms relativeCOSNormalWord_endpointMismatch_zero21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
