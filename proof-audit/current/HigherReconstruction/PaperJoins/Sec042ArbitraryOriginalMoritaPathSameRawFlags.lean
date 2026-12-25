import HigherReconstruction.PaperJoins.Sec085InitialRawDisplayOfEntirePerfectFamily

/-! Change only the auxiliary raw-triangle flags on an arbitrary existing
Morita path. Every arrow, object function, graded functor, cochain and
quasi-equivalence is the same as before. No restriction to zigzags of
single-object algebra maps and no hypothesis of an independent path. -/
noncomputable section
namespace HigherReconstruction.Periodic.Cat.Path
open HigherReconstruction.Periodic.Cat
set_option autoImplicit false
universe u v
variable {k : Type u} [Field k] {X Y : World.{u,v} k}

def selectInitialRawFlags42 (p : Path X Y) :
    Path X.B.withRawVacantTriangles85.world Y.B.withRawVacantTriangles85.world := by
  induction p with
  | forward a q =>
    exact step a.bothRawVacant85
      (a.bothRawVacant85.quasi_iff.mpr (a.quasi_iff.mp q))
  | symm p h => exact h.symm
  | comp p q h l => exact h.comp l

#print axioms selectInitialRawFlags42
end HigherReconstruction.Periodic.Cat.Path
end
