import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeOrderedPositiveWordCoefficient21
import HigherReconstruction.LOProof

/-! The product of two composable original positive word atoms is the
original concatenated word in the combined degree. Its coefficient read
is the product in the same ordinary quotient. No endpoint projection
or descended differential is used. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open PointRecovery.Morita PointRecovery.Morita.ShiftRows
open BarTriangular

variable {k : Type} [Field k] {D : Category.{0,0,1} k} {E T : D.Obj}
    (S : ShiftRows D E T) (K : Type) [Field K]

def relativeOrderedPositiveWordAppendAtom21 (i j r : Slot.{0}) (n m : ℤ)
    (bs cs : List (NonemptyBlock21 (relativeRawDegreeIndex21 S))) (hb : bs ≠ [])
    (hp : S.matrixIncidence.Path i j ((bs.map (relativeOldBlock21 S)).flatten))
    (hq : S.matrixIncidence.Path j r ((cs.map (relativeOldBlock21 S)).flatten))
    (hn : rawCobBlockWeight21 bs = n) (hm : rawCobBlockWeight21 cs = m) :
    relativeOrderedPositiveWordSupport21 S K i r (n+m) :=
  relativeOrderedPositiveWordAtom21 S K i r (n+m) (bs ++ cs)
    (fun h => hb (List.append_eq_nil_iff.mp h).1)
    (by simpa only [List.map_append, List.flatten_append] using FiniteTw.path_join hp hq)
    (by
      have h : rawCobBlockWeight21 (bs ++ cs) = rawCobBlockWeight21 bs + rawCobBlockWeight21 cs := by
        simp only [rawCobBlockWeight21, List.map_append, List.sum_append]
      rw [h, hn, hm])

theorem relativeOrderedPositiveWordAppendAtom_val21 (i j r : Slot.{0}) (n m : ℤ)
    (bs cs : List (NonemptyBlock21 (relativeRawDegreeIndex21 S))) (hb : bs ≠ []) (hc : cs ≠ [])
    (hp : S.matrixIncidence.Path i j ((bs.map (relativeOldBlock21 S)).flatten))
    (hq : S.matrixIncidence.Path j r ((cs.map (relativeOldBlock21 S)).flatten))
    (hn : rawCobBlockWeight21 bs = n) (hm : rawCobBlockWeight21 cs = m) :
    (relativeOrderedPositiveWordAppendAtom21 S K i j r n m bs cs hb hp hq hn hm).val =
      (relativeOrderedPositiveWordAtom21 S K i j n bs hb hp hn).val *
      (relativeOrderedPositiveWordAtom21 S K j r m cs hc hq hm).val := by
  change word (k:=K) (bs ++ cs) = word bs * word cs
  exact word_append bs cs

theorem relativeOrderedPositiveWordCoeff_appendAtoms21 (i j r : Slot.{0}) (n m : ℤ)
    (bs cs : List (NonemptyBlock21 (relativeRawDegreeIndex21 S))) (hb : bs ≠ []) (hc : cs ≠ [])
    (hp : S.matrixIncidence.Path i j ((bs.map (relativeOldBlock21 S)).flatten))
    (hq : S.matrixIncidence.Path j r ((cs.map (relativeOldBlock21 S)).flatten))
    (hn : rawCobBlockWeight21 bs = n) (hm : rawCobBlockWeight21 cs = m) :
    relativeOrderedPositiveWordCoeff21 S K i r (n+m)
      (relativeOrderedPositiveWordAppendAtom21 S K i j r n m bs cs hb hp hq hn hm) =
      relativeOrderedPositiveWordCoeff21 S K i j n (relativeOrderedPositiveWordAtom21 S K i j n bs hb hp hn) *
      relativeOrderedPositiveWordCoeff21 S K j r m (relativeOrderedPositiveWordAtom21 S K j r m cs hc hq hm) := by
  simp only [relativeOrderedPositiveWordAppendAtom21, relativeOrderedPositiveWordCoeff_onWord21,
    rawCobBlockWord21, List.map_append, List.prod_append, map_mul]

#print axioms relativeOrderedPositiveWordAppendAtom21
#print axioms relativeOrderedPositiveWordAppendAtom_val21
#print axioms relativeOrderedPositiveWordCoeff_appendAtoms21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
