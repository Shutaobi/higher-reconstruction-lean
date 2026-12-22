import HigherReconstruction.HHAngularCFRaw9
import HigherReconstruction.OddRoofCFSlotTheta

/- Same original frame + actual sample. The LHS executes the SOURCE
published-coordinate operators in LP before multiplication. The RHS
executes the TARGET word of actual hits. No graph renumbering, order sign
hypothesis, new operator model, or assumption about periods. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeCFTargetWord31
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge.Geometry
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
open HigherReconstruction.ContactFormal.OddLaurent HigherReconstruction.HHBarMap
open PolyComparison.Flow PolyComparison
open Grid.CFSource Grid.CFSource.Relabel
open scoped Classical
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]

private theorem one (o : Weight.Labels I) (P : Palette k I) (a : Option I → ℕ)
    (h : Option I) (v : Exterior k I) :
    Grid.CFSource.coord o h (slot o a v) =
      slot o a (((flag h).hit k).act P v) := by
  have l : Grid.CFSource.Relabel.label h = flag h := by cases h <;> rfl
  simpa only [l] using Grid.CFSource.Relabel.hit o P a h v

/-- Target leg of every graded τ on one current column, in the native
descending occurrence order and for ANY current surviving dual profile a. -/
theorem projected_target_word {T : Type*} (o : Weight.Labels I) (P : Palette k I)
    (a : Option I → ℕ) (col : T → Option I) (es : List T) (x : Exterior k I) :
    es.foldl (fun X e => Grid.CFSource.coord o (col e) X) (slot o a x) =
      slot o a (Laurent.incoming P x (es.map fun e => (flag (col e)).hit k)) := by
  induction es generalizing x with
  | nil => rfl
  | cons e es ih =>
    change es.foldl _ (Grid.CFSource.coord o (col e) (slot o a x)) =
      slot o a (Laurent.incoming P (((flag (col e)).hit k).act P x)
        (es.map fun q => (flag (col q)).hit k))
    rw [one o P]
    exact ih _

/-- The input to CF's unfused tensor-coordinate operators is the native
aerial coefficient or ground palette word itself, not a free LP element.
Valid for BOTH target types and all signed u-powers, including at b>0. -/
theorem original_term9_target_column {b m : ℕ} (o : Weight.Labels I) (P : Palette k I)
    (keys : Fin (b+1) → Weight.Key I) (w : Fin m → E P) (q : Index (profile keys) m)
    (a : Option I → ℕ) (t : Vertex b m) :
    (arrival (frame q.val.1) t).foldl (fun X e => Grid.CFSource.coord o (q.val.2 e) X)
      (slot o a (sample o keys w t)) =
    slot o a (Laurent.incoming P (sample o keys w t)
      ((arrival (frame q.val.1) t).map fun e => (flag (q.val.2 e)).hit k)) :=
  projected_target_word o P a q.val.2 _ _

#print axioms projected_target_word
#print axioms original_term9_target_column
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeCFTargetWord31
end
