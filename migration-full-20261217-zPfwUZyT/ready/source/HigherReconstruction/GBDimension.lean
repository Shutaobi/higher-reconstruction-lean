import HigherReconstruction.GBRead
import HigherReconstruction.GBSpan
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# The deleted quotient has exactly eleven dimensions, with explicit normal words
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Deleted
open Edge
universe u
variable {K B : Type u} [Field K] [Ring B] [Algebra K B]
set_option maxHeartbeats 1800000



variable {D : Undeformed K B} (p : Presented D)

/-- In order: four vertices, four arrows, one return via +,
and the two paths interchanging leaves. -/
def coordinates : Rows K ≃ₗ[K] Q D :=
  LinearEquiv.ofBijective (encode (remaining p))
    ⟨injective (components p),surjective p⟩

include p in
theorem eleven : Module.finrank K (Q D) = 11 := by
  rw [←(coordinates p).finrank_eq]
  exact (Module.finrank_pi K).trans (Fintype.card_fin 11)

include p in
theorem eleven_span : Module.finrank K
    (B ⧸ Submodule.span K {z | ∃ a b : B, a * D.E 1 * b = z}) = 11 := eleven p

#print axioms coordinates
#print axioms eleven_span
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Deleted

