import HigherReconstruction.DiagonalBRTVFiniteClosedGradedRetract21

/-! Name the ordinary boundary proposition at an abstract table
so the applications do not elaborate its dependent carrier twice. -/
namespace HigherReconstruction.PointRecovery.Morita.Table
universe u v w
variable {k : Type u} [Field k] {S : Type w}

def DegreeMinusOneBoundary21 (C : Table.{u,v,w} k S) (X : S)
    (z : (C.hom X X).X 0) : Prop :=
  ∃ h : (C.hom X X).X (-1), (C.hom X X).d (-1) h = z

#print axioms DegreeMinusOneBoundary21
end HigherReconstruction.PointRecovery.Morita.Table
