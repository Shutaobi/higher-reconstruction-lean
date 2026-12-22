import HigherReconstruction.HRMarkedCFActualArcOrderedValues31

/-! In the true ordered parent graph, concatenating the two actual
subwords applies the inside incoming subsequence first, followed by
the genuinely reattached outside subsequence, at each original vertex. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.Cross.Matrix
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open scoped Classical
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I] {b m : ℕ}

omit [Fintype I] [DecidableEq I] in
theorem cfActualArcIncomingColours_append31 (l r : List (CFActualColouredArc31 b m I))
    (v : Vertex b m) :
    cfActualArcIncomingColours31 (l++r) v =
      cfActualArcIncomingColours31 l v ++ cfActualArcIncomingColours31 r v := by
  rw [cfActualArcIncomingColours31,List.filter_append,List.map_append]
  rfl

def cfActualArcIncomingAt31 (P : Palette k I)
    (l : List (CFActualColouredArc31 b m I))
    (x : Inputs (Vertex b m) k I) (v : Vertex b m) : Exterior k I :=
  Laurent.incoming P (x v) ((cfActualArcIncomingColours31 l v).map (fun r => (flag r).hit k))

theorem cfActualArcIncomingAt_append31 (P : Palette k I)
    (l r : List (CFActualColouredArc31 b m I)) (x : Inputs (Vertex b m) k I) (v : Vertex b m) :
    cfActualArcIncomingAt31 P (l++r) x v =
      cfActualArcIncomingAt31 P r (cfActualArcIncomingAt31 P l x) v := by
  simp only [cfActualArcIncomingAt31,cfActualArcIncomingColours_append31,List.map_append,
    Laurent.incoming,List.foldl_append]

theorem cfActualArcOrderedValue_read31 (P : Palette k I)
    (l : List (CFActualColouredArc31 b m I)) (x : Inputs (Vertex b m) k I) :
    cfActualArcOrderedValue31 P x l = ((vertices b m).map (cfActualArcIncomingAt31 P l x)).prod := rfl

#print axioms cfActualArcIncomingColours_append31
#print axioms cfActualArcIncomingAt_append31
#print axioms cfActualArcOrderedValue_read31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.Cross.Matrix
