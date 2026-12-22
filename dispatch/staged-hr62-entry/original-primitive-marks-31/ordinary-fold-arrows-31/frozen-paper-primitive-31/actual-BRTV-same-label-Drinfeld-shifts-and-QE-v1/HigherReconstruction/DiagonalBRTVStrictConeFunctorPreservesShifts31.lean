import HigherReconstruction.DiagonalBRTVStrictConeFunctorHGradedOps31
import HigherReconstruction.DiagonalBRTVAdmitShift
import HigherReconstruction.DiagonalBRTVExactDrinfeldFreeModel31

/-! A strict dg functor preserves an actual graded shift; for a
same-label free quotient this holds for every quotient label, even
before proving pretriangulatedness of the quotient. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table
open DiagonalClasses (onH)
universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
variable {L : Table.{u,v,w} k S} {M : Table.{u,v,t} k T} {G : S → T}

theorem StrictConeFunctor31.imageShift31 (f : StrictConeFunctor31 L M G) {A B : S} {n : ℤ}
    (h : L.Shift A B n) : M.Shift (G A) (G B) n := by
  obtain ⟨a,b,ha,hb⟩ := h
  exact ⟨onH (f.map A B) n a,onH (f.map B A) (-n) b,
    (f.onHComp31 (neg_add_cancel n) b a).symm.trans
      ((congrArg (onH (f.map A A) 0) ha).trans (f.onHUnit31 A)),
    (f.onHComp31 (add_neg_cancel n) a b).symm.trans
      ((congrArg (onH (f.map B B) 0) hb).trans (f.onHUnit31 B))⟩

theorem StrictConeFunctor31.shifts_of_labelSurjective31 (f : StrictConeFunctor31 L M G)
    (hG : Function.Surjective G) (h : L.Shifts) : M.Shifts := by
  intro B n
  obtain ⟨B,rfl⟩ := hG B
  obtain ⟨A,hA⟩ := h B n
  exact ⟨G A,f.imageShift31 hA⟩

theorem ExactDrinfeldFreeModel31.shifts31 {Acy : S → Prop} (Q : ExactDrinfeldFreeModel31.{u,v,w,t} L Acy)
    (h : L.Shifts) : Q.dg.Shifts :=
  Q.ingress.shifts_of_labelSurjective31 (fun A => ⟨A,rfl⟩) h

#print axioms StrictConeFunctor31.imageShift31
#print axioms StrictConeFunctor31.shifts_of_labelSurjective31
#print axioms ExactDrinfeldFreeModel31.shifts31
end HigherReconstruction.PointRecovery.Morita.Table
end
