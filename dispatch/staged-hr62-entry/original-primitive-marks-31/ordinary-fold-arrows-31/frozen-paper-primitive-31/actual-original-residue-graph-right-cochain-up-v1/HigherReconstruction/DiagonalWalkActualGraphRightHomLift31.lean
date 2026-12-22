import HigherReconstruction.DiagonalBRTVBoundedQuotientTableHomLift31
import HigherReconstruction.DiagonalWalkCoeffs

/-! Lift just the literal right inclusion of the original graph.
The target is the Hom-lift of that graph, not a new graph constructed
from a lifted embedding. The labels and right Hom rows are unchanged. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open Walk TableHomLift31
universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
variable {L : Table.{u,v,w} k S} {M : Table.{u,v,t} k T}

def rightHomLift31 (F : L.Embedding M) :
    (liftTable M).Embedding (liftTable (glue F)) :=
  ⟨Sum.inr, (liftTable M).identity⟩

def rightHomLiftTotal31 (F : L.Embedding M) : Total (rightHomLift31 F) :=
  fun _ _ _ => Function.bijective_id

theorem rightHomLift_push_up31 (F : L.Embedding M) (x y : T) (n : ℤ)
    (a : (M.hom x y).X n) :
    (rightHomLift31 F).push x y n (componentEquiv (M.hom x y) n a) =
      componentEquiv ((glue F).hom (.inr x) (.inr y)) n ((right F).push x y n a) := rfl

#print axioms rightHomLiftTotal31
#print axioms rightHomLift_push_up31
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
