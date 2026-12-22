import HigherReconstruction.GBRows

/-!
# The eleven candidate normal words, linearly extended
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Deleted
open Edge
universe u
variable {K B : Type u} [Field K] [Ring B] [Algebra K B]
set_option maxHeartbeats 1800000



variable (L : Arms B)

def encode : Rows K →ₗ[K] B where
  toFun x :=
    x 0 • L.E 0 +
    x 1 • L.E 2 +
    x 2 • L.E 3 +
    x 3 • L.E 4 +
    x 4 • L.U +
    x 5 • L.V' +
    x 6 • L.P +
    x 7 • L.Q' +
    x 8 • (L.U * L.V') +
    x 9 • (L.V' * L.P) +
    x 10 • (L.Q' * L.U)
  map_add' := by
    intro x y
    simp only [Pi.add_apply,add_smul]
    abel
  map_smul' := by
    intro k x
    simp only [Pi.smul_apply,RingHom.id_apply,smul_add,smul_smul,smul_eq_mul]

theorem expand (x : Rows K) : encode L x =
    x 0 • L.E 0 +
    x 1 • L.E 2 +
    x 2 • L.E 3 +
    x 3 • L.E 4 +
    x 4 • L.U +
    x 5 • L.V' +
    x 6 • L.P +
    x 7 • L.Q' +
    x 8 • (L.U * L.V') +
    x 9 • (L.V' * L.P) +
    x 10 • (L.Q' * L.U) := rfl

theorem unit : encode L (seed K) = 1 := by simp [expand,seed,L.one]

#print axioms encode
#print axioms unit
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Deleted

