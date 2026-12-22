import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeNormalBlockRing21
import HigherReconstruction.LQProof

/-! Cutting around an actual nonempty original block recovers the two
named ends of that block, hence the endpoint-typed prefix and suffix.
This is an old path fact, not a statement about a quotient kernel. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open PointRecovery.Morita PointRecovery.Morita.ShiftRows
open BarTriangular
variable {k : Type} [Field k] {D : Category.{0,0,1} k} {E T : D.Obj}
    (S : ShiftRows D E T)

theorem relativeCOSPlacedOrderedContext_pathEnds21 {i j a z : Slot.{0}}
    (pre post : List (NonemptyBlock21 (relativeRawDegreeIndex21 S)))
    (b : NonemptyBlock21 (relativeRawDegreeIndex21 S))
    (hb : S.matrixIncidence.Path a z (relativeOldBlock21 S b))
    (hp : S.matrixIncidence.Path i j (((pre ++ (b :: post)).map (relativeOldBlock21 S)).flatten)) :
    S.matrixIncidence.Path i a ((pre.map (relativeOldBlock21 S)).flatten) ∧
      S.matrixIncidence.Path z j ((post.map (relativeOldBlock21 S)).flatten) := by
  have hp' : S.matrixIncidence.Path i j
      ((pre.map (relativeOldBlock21 S)).flatten ++
        (relativeOldBlock21 S b ++ (post.map (relativeOldBlock21 S)).flatten)) := by
    simpa only [List.map_append, List.flatten_append, List.map_cons, List.flatten_cons] using hp
  obtain ⟨x,hpre,hrest⟩ := FiniteTw.Composable.cut (G:=S.matrixIncidence) hp'
  obtain ⟨y,hblock,hpost⟩ := FiniteTw.Composable.cut (G:=S.matrixIncidence) hrest
  have hn : relativeOldBlock21 S b ≠ [] := by
    rcases b with ⟨l,hl⟩
    cases l with
    | nil => exact (hl rfl).elim
    | cons a l => exact List.cons_ne_nil _ _
  obtain ⟨hx,hy⟩ := FiniteTw.Composable.ends hblock hb hn
  subst x
  subst y
  exact ⟨hpre,hpost⟩

#print axioms relativeCOSPlacedOrderedContext_pathEnds21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
