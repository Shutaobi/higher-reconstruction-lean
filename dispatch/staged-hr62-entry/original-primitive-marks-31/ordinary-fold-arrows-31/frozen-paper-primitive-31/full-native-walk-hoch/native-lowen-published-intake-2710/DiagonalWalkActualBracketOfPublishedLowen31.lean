import HigherReconstruction.DiagonalWalkNativeLowenPublishedInstance31
import HigherReconstruction.DiagonalWalkActualBracketOfLowen31

/-! Bind the ordinary published graded-quiver law to the original
Hochschild H classes, using the checked internal cochain identification
and the checked original boundary calculus.  The same literal strict
full restriction preserves these brackets.  Bijectivity, density and
canonical formality are not part of this input or output. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open DiagonalClasses DiagonalTower
universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
variable {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
variable {A : L.Embedding M} {p q : ℤ}
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 145000

def actualWalkBracketOfPublishedLowen31 (J : LiteralLowenSuspendedQuiverJacobi31 L) :
    ActualWalkBracket31 L :=
  actualWalkBracketOfLowen31 J.toExactLaw

theorem actualWalkPublishedLowen_class31 (J : LiteralLowenSuspendedQuiverJacobi31 L)
    (c : Cycle L (p+1)) (d : Cycle L (q+1)) :
    actualWalkClass31 (nativeWalkCycleBracket31 J.toExactLaw c d) =
      (actualWalkBracketOfPublishedLowen31 J).run p q (actualWalkClass31 c) (actualWalkClass31 d) := by
  apply (actualWalkBracketOfPublishedLowen31 J).class_of
  intro x y n w h
  exact nativeWalkCycleBracket31_read J.toExactLaw c d w h

theorem actualWalkPublishedLowen_pull31 (Jl : LiteralLowenSuspendedQuiverJacobi31 L)
    (Jm : LiteralLowenSuspendedQuiverJacobi31 M) (t : Total A)
    (x : H (actualWalkHochschild31 M) (p+1)) (y : H (actualWalkHochschild31 M) (q+1)) :
    actualWalkPullH31 t (p+q+1) ((actualWalkBracketOfPublishedLowen31 Jm).run p q x y) =
      (actualWalkBracketOfPublishedLowen31 Jl).run p q
        (actualWalkPullH31 t (p+1) x) (actualWalkPullH31 t (q+1) y) :=
  actualWalkPullH31_bracket (actualWalkBracketOfPublishedLowen31 Jl)
    (actualWalkBracketOfPublishedLowen31 Jm) t x y

#print axioms actualWalkBracketOfPublishedLowen31
#print axioms actualWalkPublishedLowen_class31
#print axioms actualWalkPublishedLowen_pull31
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
