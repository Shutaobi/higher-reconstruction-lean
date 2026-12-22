import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeOrderedPlacedContext21
import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeOrderedLocalUnitGeometry21

/-! For actual right absorption, either old path witness gives the
same cut after the given nonempty block. The terminal end and the
literal prefix concatenation are retained, with no quotient claim. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open PointRecovery.Morita PointRecovery.Morita.ShiftRows
open BarTriangular
variable {k : Type} [Field k] {D : Category.{0,0,1} k} {E T : D.Obj}
    (S : ShiftRows D E T)

theorem relativeCOSPlacedRightUnit_pathReflection21 {i j a z : Slot.{0}}
    (pre post : List (NonemptyBlock21 (relativeRawDegreeIndex21 S)))
    (b : NonemptyBlock21 (relativeRawDegreeIndex21 S))
    (hb : S.matrixIncidence.Path a z (relativeOldBlock21 S b))
    (h : S.matrixIncidence.Path i j
        (((pre ++ (b :: relativeCOSLocalUnitBlock21 S z :: post)).map (relativeOldBlock21 S)).flatten) ∨
      S.matrixIncidence.Path i j (((pre ++ (b :: post)).map (relativeOldBlock21 S)).flatten)) :
    S.matrixIncidence.Path i z (((pre ++ [b]).map (relativeOldBlock21 S)).flatten) ∧
      S.matrixIncidence.Path z j ((post.map (relativeOldBlock21 S)).flatten) := by
  rcases h with h | h
  · have e : (pre ++ [b]) ++ (relativeCOSLocalUnitBlock21 S z :: post) =
        pre ++ (b :: relativeCOSLocalUnitBlock21 S z :: post) := List.append_assoc pre [b] _
    have h' : S.matrixIncidence.Path i j
        ((((pre ++ [b]) ++ (relativeCOSLocalUnitBlock21 S z :: post)).map
          (relativeOldBlock21 S)).flatten) := by
      rw [e]
      exact h
    exact relativeCOSPlacedOrderedContext_pathEnds21 S (pre ++ [b]) post
      (relativeCOSLocalUnitBlock21 S z) (relativeCOSLocalUnitBlock_path21 S z) h'
  · obtain ⟨hpre,hpost⟩ := relativeCOSPlacedOrderedContext_pathEnds21 S pre post b hb h
    refine ⟨?_,hpost⟩
    have e : (([b].map (relativeOldBlock21 S)).flatten) = relativeOldBlock21 S b :=
      List.append_nil _
    rw [List.map_append, List.flatten_append, e]
    exact FiniteTw.path_join hpre hb

#print axioms relativeCOSPlacedRightUnit_pathReflection21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
