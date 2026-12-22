import HigherReconstruction.GOAmbient
import HigherReconstruction.D5Derivation

/-!
# Differentiating linear factorizations produces genuine null-homotopies
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.GeometryMap.Reduction
open FiniteQuotient FiniteQuotient.Recognition FiniteQuotient.Recognition.Periodic
open Singular Formal.V
open scoped Classical
universe u
variable {K : Type u} [Field K] [CharZero K] {c : K}
set_option maxRecDepth 4800
set_option maxHeartbeats 1600000



variable {m n : ℕ} (v : Formal.V)
def nabla (a : Fin n → S K) : Fin n → S K := fun j => deriv v (a j)

omit [CharZero K] in
theorem nabla_add (a b : Fin n → S K) :
    nabla v (a+b) = nabla v a + nabla v b := by
  funext i;exact deriv_add v _ _

omit [CharZero K] in
theorem nabla_scale (r : S K) (a : Fin n → S K) :
    nabla v (r • a) = deriv v r • a + r • nabla v a := by
  funext i;exact deriv_mul v _ _

def diff (A : (Fin m → S K) →ₗ[S K] (Fin n → S K)) :
    (Fin m → S K) →ₗ[S K] (Fin n → S K) where
  toFun a := nabla v (A a) - A (nabla v a)
  map_add' a b := by
    rw [map_add,nabla_add,nabla_add,map_add,add_sub_add_comm]
  map_smul' r a := by
    simp only [RingHom.id_apply,map_smul,nabla_scale,map_add,add_sub_add_left_eq_sub,smul_sub]

theorem homotopy (d : Pair (equation c) m n) (a : Fin n → S K) :
    diff v d.A (d.B a) + d.A (diff v d.B a) = deriv v (H_c c) • a := by
  change nabla v (d.A (d.B a)) - d.A (nabla v (d.B a)) +
    d.A (nabla v (d.B a) - d.B (nabla v a)) = _
  rw [map_sub,d.AB,d.AB,nabla_scale,sub_add_sub_cancel,add_sub_cancel_right]
  rfl

#print axioms nabla_scale
#print axioms diff
#print axioms homotopy

end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.GeometryMap.Reduction

