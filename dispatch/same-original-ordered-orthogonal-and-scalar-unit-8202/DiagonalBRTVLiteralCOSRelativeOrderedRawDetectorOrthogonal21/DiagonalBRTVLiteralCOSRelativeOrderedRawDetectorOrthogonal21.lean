import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeOrderedLocalUnitGeometry21
import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeOrderedRawDetectorZeroContexts21

/-! The two different original local unit labels never form a composable
block word, even with arbitrary original prefix and suffix lists. This
is the actual orthogonal relation, not a relation with the raw unit. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open PointRecovery.Morita PointRecovery.Morita.ShiftRows
open BarTriangular
variable {k : Type} [Field k] {D : Category.{0,0,1} k} {E T : D.Obj}
    (S : ShiftRows D E T)

theorem relativeCOSLocalUnitBlock_pathEnds21 (t : Slot.{0}) {x y : Slot.{0}}
    (p : S.matrixIncidence.Path x y (relativeOldBlock21 S (relativeCOSLocalUnitBlock21 S t))) :
    x = t ∧ y = t := by
  have h : relativeOldBlock21 S (relativeCOSLocalUnitBlock21 S t) ≠ [] :=
    List.cons_ne_nil _ _
  exact FiniteTw.Composable.ends p (relativeCOSLocalUnitBlock_path21 S t) h

theorem relativeCOSLocalUnitOrthogonal_pathFalse21 (i j a b : Slot.{0})
    (pre post : List (NonemptyBlock21 (relativeRawDegreeIndex21 S))) (hab : a ≠ b)
    (p : S.matrixIncidence.Path i j
      (((pre ++ (relativeCOSLocalUnitBlock21 S a :: relativeCOSLocalUnitBlock21 S b :: post)).map
        (relativeOldBlock21 S)).flatten)) : False := by
  let u := relativeCOSLocalUnitBlock21 S a
  let v := relativeCOSLocalUnitBlock21 S b
  have hp : S.matrixIncidence.Path i j
      ((pre.map (relativeOldBlock21 S)).flatten ++
        (relativeOldBlock21 S u ++
          (relativeOldBlock21 S v ++ (post.map (relativeOldBlock21 S)).flatten))) := by
    simpa only [List.map_append, List.flatten_append, List.map_cons, List.flatten_cons, u, v] using p
  obtain ⟨x,_,hp⟩ := FiniteTw.Composable.cut (G:=S.matrixIncidence) hp
  obtain ⟨y,ha,hp⟩ := FiniteTw.Composable.cut (G:=S.matrixIncidence) hp
  obtain ⟨z,hb,_⟩ := FiniteTw.Composable.cut (G:=S.matrixIncidence) hp
  exact hab ((relativeCOSLocalUnitBlock_pathEnds21 S a ha).2.symm.trans
    (relativeCOSLocalUnitBlock_pathEnds21 S b hb).1)

variable (K : Type) [Field K]

theorem relativeCOSOrderedRawDetector_orthogonalContext21 (i j a b : Slot.{0}) (n : ℤ)
    (pre post : List (NonemptyBlock21 (relativeRawDegreeIndex21 S))) (hab : a ≠ b) :
    relativeCOSOrderedRawDetector21 S K i j n
      (rawCobBlockWord21 K
        (pre ++ (relativeCOSLocalUnitBlock21 S a :: relativeCOSLocalUnitBlock21 S b :: post))) = 0 := by
  apply relativeCOSOrderedRawDetector_rejectWord21
  intro h
  exact relativeCOSLocalUnitOrthogonal_pathFalse21 S i j a b pre post hab h.2.1

#print axioms relativeCOSLocalUnitBlock_pathEnds21
#print axioms relativeCOSLocalUnitOrthogonal_pathFalse21
#print axioms relativeCOSOrderedRawDetector_orthogonalContext21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
