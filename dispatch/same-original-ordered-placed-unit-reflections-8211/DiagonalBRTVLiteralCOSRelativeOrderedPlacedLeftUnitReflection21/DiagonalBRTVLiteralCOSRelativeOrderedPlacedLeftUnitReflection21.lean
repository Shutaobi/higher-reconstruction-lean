import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeOrderedPlacedContext21
import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeOrderedLocalUnitGeometry21

/-! For the actual left absorption relation, either literal path
witness forces the same insertion cut of the original local unit.
The following nonempty old block is the given one, not a chosen
replacement. No evaluator or ring congruence is used. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open PointRecovery.Morita PointRecovery.Morita.ShiftRows
open BarTriangular
variable {k : Type} [Field k] {D : Category.{0,0,1} k} {E T : D.Obj}
    (S : ShiftRows D E T)

theorem relativeCOSPlacedLeftUnit_pathReflection21 {i j a z : Slot.{0}}
    (pre post : List (NonemptyBlock21 (relativeRawDegreeIndex21 S)))
    (b : NonemptyBlock21 (relativeRawDegreeIndex21 S))
    (hb : S.matrixIncidence.Path a z (relativeOldBlock21 S b))
    (h : S.matrixIncidence.Path i j
        (((pre ++ (relativeCOSLocalUnitBlock21 S a :: b :: post)).map (relativeOldBlock21 S)).flatten) ∨
      S.matrixIncidence.Path i j (((pre ++ (b :: post)).map (relativeOldBlock21 S)).flatten)) :
    S.matrixIncidence.Path i a ((pre.map (relativeOldBlock21 S)).flatten) ∧
      S.matrixIncidence.Path a j (((b :: post).map (relativeOldBlock21 S)).flatten) := by
  rcases h with h | h
  · exact relativeCOSPlacedOrderedContext_pathEnds21 S pre (b :: post)
      (relativeCOSLocalUnitBlock21 S a) (relativeCOSLocalUnitBlock_path21 S a) h
  · obtain ⟨hpre,hpost⟩ := relativeCOSPlacedOrderedContext_pathEnds21 S pre post b hb h
    refine ⟨hpre,?_⟩
    simpa only [List.map_cons, List.flatten_cons] using FiniteTw.path_join hb hpost

#print axioms relativeCOSPlacedLeftUnit_pathReflection21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
