import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeOrderedRawDetectorOrthogonal21
import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeOrderedRawRelationWordReads21

/-! First exact fixed-corner filter: a word sandwiched by the original
two local units, not the external unit. The actual detector accepts
it exactly in those ordered endpoints and its old integral degree,
with the original inside word composable. Empty inside is permitted. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open PointRecovery.Morita PointRecovery.Morita.ShiftRows
open BarTriangular
variable {k : Type} [Field k] {D : Category.{0,0,1} k} {E T : D.Obj}
    (S : ShiftRows D E T)

abbrev relativeCOSOrderedLiteralSandwichWord21 (i j : Slot.{0})
    (bs : List (NonemptyBlock21 (relativeRawDegreeIndex21 S))) :
    List (NonemptyBlock21 (relativeRawDegreeIndex21 S)) :=
  relativeCOSLocalUnitBlock21 S i :: (bs ++ [relativeCOSLocalUnitBlock21 S j])

theorem relativeCOSOrderedLiteralSandwich_flatten21 (i j : Slot.{0})
    (bs : List (NonemptyBlock21 (relativeRawDegreeIndex21 S))) :
    ((relativeCOSOrderedLiteralSandwichWord21 S i j bs).map (relativeOldBlock21 S)).flatten =
      relativeOldBlock21 S (relativeCOSLocalUnitBlock21 S i) ++
        ((bs.map (relativeOldBlock21 S)).flatten ++ relativeOldBlock21 S (relativeCOSLocalUnitBlock21 S j)) := by
  have e : (([relativeCOSLocalUnitBlock21 S j].map (relativeOldBlock21 S)).flatten) =
      relativeOldBlock21 S (relativeCOSLocalUnitBlock21 S j) := List.append_nil _
  change relativeOldBlock21 S (relativeCOSLocalUnitBlock21 S i) ++
      (((bs ++ [relativeCOSLocalUnitBlock21 S j]).map (relativeOldBlock21 S)).flatten) = _
  rw [List.map_append, List.flatten_append, e]

theorem relativeCOSOrderedLiteralSandwich_weight21 (i j : Slot.{0})
    (bs : List (NonemptyBlock21 (relativeRawDegreeIndex21 S))) :
    rawCobBlockWeight21 (relativeCOSOrderedLiteralSandwichWord21 S i j bs) =
      rawCobBlockWeight21 bs := by
  calc
    _ = rawCobBlockWeight21 (bs ++ [relativeCOSLocalUnitBlock21 S j]) :=
      relativeCOSLocalUnitContext_weight21 S i [] (bs ++ [relativeCOSLocalUnitBlock21 S j])
    _ = rawCobBlockWeight21 bs := by
      simpa only [List.append_nil] using relativeCOSLocalUnitContext_weight21 S j bs []

theorem relativeCOSOrderedLiteralSandwich_pathEnds21 (i j : Slot.{0}) {p q : Slot.{0}}
    (bs : List (NonemptyBlock21 (relativeRawDegreeIndex21 S)))
    (h : S.matrixIncidence.Path p q
      ((relativeCOSOrderedLiteralSandwichWord21 S i j bs).map (relativeOldBlock21 S)).flatten) :
    p = i ∧ q = j ∧ S.matrixIncidence.Path i j ((bs.map (relativeOldBlock21 S)).flatten) := by
  rw [relativeCOSOrderedLiteralSandwich_flatten21 S i j bs] at h
  obtain ⟨x,hl,h⟩ := FiniteTw.Composable.cut (G:=S.matrixIncidence) h
  obtain ⟨y,hm,hr⟩ := FiniteTw.Composable.cut (G:=S.matrixIncidence) h
  obtain ⟨hp,hx⟩ := relativeCOSLocalUnitBlock_pathEnds21 S i hl
  obtain ⟨hy,hq⟩ := relativeCOSLocalUnitBlock_pathEnds21 S j hr
  refine ⟨hp,hq,?_⟩
  simpa only [hx,hy] using hm

theorem relativeCOSOrderedLiteralSandwich_accepts_iff21 (i j p q : Slot.{0}) (n : ℤ)
    (bs : List (NonemptyBlock21 (relativeRawDegreeIndex21 S))) :
    relativeCOSOrderedDetectorAccepts21 S p q n
        (FreeMonoid.ofList (relativeCOSOrderedLiteralSandwichWord21 S i j bs)) ↔
      p = i ∧ q = j ∧ S.matrixIncidence.Path i j ((bs.map (relativeOldBlock21 S)).flatten) ∧
        rawCobBlockWeight21 bs = n := by
  let w := relativeCOSOrderedLiteralSandwichWord21 S i j bs
  change (w ≠ [] ∧ S.matrixIncidence.Path p q ((w.map (relativeOldBlock21 S)).flatten) ∧
      rawCobBlockWeight21 w = n) ↔ _
  have hw : rawCobBlockWeight21 w = rawCobBlockWeight21 bs :=
    relativeCOSOrderedLiteralSandwich_weight21 S i j bs
  rw [hw]
  constructor
  · intro h
    obtain ⟨hp,hq,hpath⟩ := relativeCOSOrderedLiteralSandwich_pathEnds21 S i j bs h.2.1
    exact ⟨hp,hq,hpath,h.2.2⟩
  · rintro ⟨hp,hq,hpath,hdeg⟩
    subst p
    subst q
    refine ⟨List.cons_ne_nil _ _,?_,hdeg⟩
    have hf : ((w.map (relativeOldBlock21 S)).flatten) =
        relativeOldBlock21 S (relativeCOSLocalUnitBlock21 S i) ++
          ((bs.map (relativeOldBlock21 S)).flatten ++ relativeOldBlock21 S (relativeCOSLocalUnitBlock21 S j)) :=
      relativeCOSOrderedLiteralSandwich_flatten21 S i j bs
    rw [hf]
    exact FiniteTw.path_join (relativeCOSLocalUnitBlock_path21 S i)
      (FiniteTw.path_join hpath (relativeCOSLocalUnitBlock_path21 S j))

variable (K : Type) [Field K]

theorem relativeCOSOrderedLiteralSandwich_raw21 (i j : Slot.{0})
    (bs : List (NonemptyBlock21 (relativeRawDegreeIndex21 S))) :
    rawCobBlockWord21 K (relativeCOSOrderedLiteralSandwichWord21 S i j bs) =
      bareCobOneBlock21 K [relativeRawUnitLetter21 S i] * rawCobBlockWord21 K bs *
        bareCobOneBlock21 K [relativeRawUnitLetter21 S j] := by
  simpa only [relativeCOSRawOrdinaryWord_single21 S K, relativeCOSRawOrdinaryUnit_bareBlock21 S K] using
    relativeCOSRawOrdinaryWord_sandwich21 S K [relativeCOSLocalUnitBlock21 S i] bs
      [relativeCOSLocalUnitBlock21 S j]

#print axioms relativeCOSOrderedLiteralSandwich_flatten21
#print axioms relativeCOSOrderedLiteralSandwich_weight21
#print axioms relativeCOSOrderedLiteralSandwich_pathEnds21
#print axioms relativeCOSOrderedLiteralSandwich_accepts_iff21
#print axioms relativeCOSOrderedLiteralSandwich_raw21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
