import HigherReconstruction.GBDimension
import HigherReconstruction.FWFinite
import Mathlib.LinearAlgebra.Dimension.DivisionRing

/-!
# When the full dimension is sixty, the bivalent ideal has dimension forty-nine
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Deleted
open Edge
universe u
variable {K B : Type u} [Field K] [Ring B] [Algebra K B]
set_option maxHeartbeats 1800000



variable {D : Undeformed K B} (p : Presented D)

include p in
theorem forty_nine (h : Module.finrank K B = 60) :
    Module.finrank K (Submodule.span K {z | ∃ a b : B, a * D.E 1 * b = z}) = 49 := by
  letI := Length.finite p
  have hz := (Submodule.span K {z | ∃ a b : B, a * D.E 1 * b = z}).finrank_quotient_add_finrank
  rw [h,eleven_span p] at hz
  omega

#print axioms forty_nine
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Deleted

