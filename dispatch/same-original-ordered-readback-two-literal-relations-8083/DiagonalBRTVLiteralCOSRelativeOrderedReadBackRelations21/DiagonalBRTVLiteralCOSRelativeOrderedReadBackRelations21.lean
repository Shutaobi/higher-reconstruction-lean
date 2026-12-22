import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeOrderedPositiveReadBack21

/-! Both actual ordered kernel-generator shapes of COS Corollary 3.10
under the original word readback. A separate singleton unit is absorbed
at a compatible cut in a nonempty old word, whereas a longer block
containing an old unit is zero even in a larger product. This never
identifies a local vertex with the raw scalar unit. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open PointRecovery.Morita PointRecovery.Morita.ShiftRows
open BarTriangular
variable {k : Type} [Field k] {D : Category.{0,0,1} k} {E T : D.Obj}
    (S : ShiftRows D E T) (K : Type) [Field K]

def relativeCOSLocalUnitBlock21 (j : Slot.{0}) : NonemptyBlock21 (relativeRawDegreeIndex21 S) :=
  ⟨[relativeRawUnitLetter21 S j], List.cons_ne_nil _ _⟩

theorem relativeCOSLocalUnitBlock_read21 (j : Slot.{0}) :
    relativeNormalBlockMk21 S K (bareBlock21 K (relativeCOSLocalUnitBlock21 S j)) =
      relativeProjectedVertex21 S K j :=
  (relativeProjectedJ_nonempty21 S K (w:=[relativeRawUnitLetter21 S j])
    (List.cons_ne_nil _ _)).symm

theorem relativeCOSReadBack_insertLocalUnit21 {i j r : Slot.{0}}
    (pre post : List (NonemptyBlock21 (relativeRawDegreeIndex21 S)))
    (hp : S.matrixIncidence.Path i j ((pre.map (relativeOldBlock21 S)).flatten))
    (hq : S.matrixIncidence.Path j r ((post.map (relativeOldBlock21 S)).flatten))
    (hne : pre ++ post ≠ []) :
    relativeNormalBlockMk21 S K
        (rawCobBlockWord21 K (pre ++ (relativeCOSLocalUnitBlock21 S j :: post))) =
      relativeNormalBlockMk21 S K (rawCobBlockWord21 K (pre ++ post)) := by
  have hin : relativeNormalBlockMk21 S K
      (rawCobBlockWord21 K (pre ++ (relativeCOSLocalUnitBlock21 S j :: post))) =
      relativeNormalBlockMk21 S K (rawCobBlockWord21 K pre) *
        (relativeProjectedVertex21 S K j *
          relativeNormalBlockMk21 S K (rawCobBlockWord21 K post)) := by
    simp only [rawCobBlockWord21, List.map_append, List.prod_append, List.map_cons,
      List.prod_cons, map_mul, relativeCOSLocalUnitBlock_read21]
  have hout : relativeNormalBlockMk21 S K (rawCobBlockWord21 K (pre ++ post)) =
      relativeNormalBlockMk21 S K (rawCobBlockWord21 K pre) *
        relativeNormalBlockMk21 S K (rawCobBlockWord21 K post) := by
    simp only [rawCobBlockWord21, List.map_append, List.prod_append, map_mul]
  rw [hin, hout]
  by_cases h0 : post = []
  · have h1 : pre ≠ [] := fun h => hne (by rw [h,h0,List.nil_append])
    have h := relativeCOSPositiveWord_inCorner21 S K pre h1 hp
    have e := ((relativeProjectedCorner_mem21 S K i j _).1 h).2
    rw [← mul_assoc, e]
  · have h := relativeCOSPositiveWord_inCorner21 S K post h0 hq
    have e := ((relativeProjectedCorner_mem21 S K j r _).1 h).1
    rw [e]

theorem relativeCOSReadBack_highContext21
    (pre post : List (NonemptyBlock21 (relativeRawDegreeIndex21 S)))
    (a : Slot.{0}) (b : NonemptyBlock21 (relativeRawDegreeIndex21 S))
    (hu : relativeRawUnitLetter21 S a ∈ b.val) (hl : 2 ≤ b.val.length) :
    relativeNormalBlockMk21 S K (rawCobBlockWord21 K (pre ++ (b :: post))) = 0 := by
  have h : relativeNormalBlockMk21 S K (bareBlock21 K b) = 0 :=
    (relativeNormalBlockMk_rel21 S K (.high a b hu hl)).trans (map_zero _)
  simp only [rawCobBlockWord21, List.map_append, List.prod_append, List.map_cons,
    List.prod_cons, map_mul, h, zero_mul, mul_zero]

#print axioms relativeCOSLocalUnitBlock_read21
#print axioms relativeCOSReadBack_insertLocalUnit21
#print axioms relativeCOSReadBack_highContext21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
