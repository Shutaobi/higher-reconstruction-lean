import HigherReconstruction.FWWord
import HigherReconstruction.FWGenerate

/-!
# All ordinary deformed D₅ presentations are finite over the commutative coefficient ring
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Length
open Edge Vanish
universe u
variable {R B : Type u} [CommRing R] [Ring B] [Algebra R B] {b : Weyl.Vec R} (D : Diagram b B)


variable {D} (p : Presented D)
include p

theorem bounded : layer D 11 = ⊤ := by
  apply exhaustive D p _ _ (fun i _ => fix D i) (fun a _ => stable_arrow D a)
  rw [←show D.E 0 + D.E 1 + D.E 2 + D.E 3 + D.E 4 = 1 from p.one]
  have m (i : V) := vertex_mem D 11 i
  exact (layer D 11).add_mem ((layer D 11).add_mem ((layer D 11).add_mem
    ((layer D 11).add_mem (m 0) (m 1)) (m 2)) (m 3)) (m 4)

theorem finite : Module.Finite R B := by
  constructor
  rw [←bounded p]
  exact finite_layer D 11

#print axioms finite
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Length

