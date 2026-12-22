import HigherReconstruction.DiagonalBRTVFiniteClosedGradedRetract21
import HigherReconstruction.DiagonalSelectedTwExtraction

/-! An already chosen closed graded retract supplies its original suffix
edge. Do not pass through cohomology classes and choose a new homotopy. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Suffix
open DiagonalTower DiagonalWeights DiagonalEnriched DiagonalClasses Line
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,v,w} k S}
  {X Y : S} {n : ℤ}

def edgeOfFiniteClosedGradedRetract21 (r : L.FiniteClosedGradedRetract21 X Y n) :
    Edge L X Y n := by
  refine ⟨r.inc.val,r.proj.val,r.homotopy,r.inc.property,r.proj.property,?_⟩
  rw [r.equation,tag_sub]
  exact congrArg (· - tag (L.id X)) (tag_mul (neg_add_cancel n) r.proj.val r.inc.val)

theorem edgeOfFiniteClosedGradedRetract_read21 (r : L.FiniteClosedGradedRetract21 X Y n) :
    (edgeOfFiniteClosedGradedRetract21 r).a = r.inc.val ∧
    (edgeOfFiniteClosedGradedRetract21 r).b = r.proj.val ∧
    (edgeOfFiniteClosedGradedRetract21 r).h = r.homotopy :=
  ⟨rfl,rfl,rfl⟩

#print axioms edgeOfFiniteClosedGradedRetract21
#print axioms edgeOfFiniteClosedGradedRetract_read21
end HigherReconstruction.PointRecovery.Morita.Table.Suffix
end
