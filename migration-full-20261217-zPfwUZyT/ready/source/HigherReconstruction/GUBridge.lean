import HigherReconstruction.GUActual
import HigherReconstruction.GTActual

/-!
# The marked and central even models fit the same reduction of the matrix pair
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer
open Edge Disk GenericDoubleRoot Singular Affine
open scoped TensorProduct
attribute [local instance] Disk.Ordered.scalars
universe u
variable {K : Type u} [Field K] {c : K}
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 3000000
open FiniteQuotient FiniteQuotient.Standard Cech BalancedModel

namespace GeometryMap
variable [CharZero K] {M : Type u} [AddCommGroup M] [Module (Local.BaseRing c) M]
    [Module K M] [IsScalarTower K (Local.BaseRing c) M]

set_option maxRecDepth 8000
set_option maxHeartbeats 4500000

open FiniteQuotient.Recognition.Periodic
attribute [local instance] local_ring noeth

namespace Reduction

attribute [local instance] Fibre.MF.scalars
variable [Module (S K) M] [IsScalarTower (S K) (Local.BaseRing c) M]
open Chart
namespace Model
variable (U : Model c M)

omit [Module K M] [IsScalarTower K (Local.BaseRing c) M] in
theorem central_class (z : U.reduced.ZE K) :
    U.centralEven.classes.q z =
    Ideal.Quotient.mk (freeIdeal (centralRing K) U.surface.Coker) (U.zeroFrame.act z) := rfl

/-- Retagging only the equation preserves the complex definitionally;
the actual specialization is the one over the indicated D₅ surface. -/
def reducedEven : U.reduced.Even K (Stable (centralRing K) U.surface.Coker) where
  classes := U.centralEven.classes
  one := U.centralEven.one
  mul := U.centralEven.mul

variable (φ : Stable (Local.BaseRing c) M ≃ₐ[K] Disk.Quot c)

theorem marked_class (z : U.mf.ZE K) :
    (U.markedEven φ).classes.q z =
      φ (Ideal.Quotient.mk (freeIdeal (Local.BaseRing c) M) (U.frame.act z)) := rfl

theorem reduction_square (q : U.actualCut) (z : U.mf.ZE K) :
    ∃ (a : Module.End (Local.BaseRing c) M)
      (b : Module.End (centralRing K) U.surface.Coker),
    (U.markedEven φ).classes.q z =
      φ (Ideal.Quotient.mk (freeIdeal (Local.BaseRing c) M) a) ∧
    U.reducedEven.classes.q ((U.mf.cut (Fibre.actual K)).flip.cycles z) =
      Ideal.Quotient.mk (freeIdeal (centralRing K) U.surface.Coker) b ∧
    ∀ x, U.over q (a x) = b (U.over q x) :=
  ⟨U.frame.act z,U.zeroFrame.act ((U.mf.cut (Fibre.actual K)).flip.cycles z),
    rfl,rfl,U.over_action q z⟩

#print axioms reducedEven
#print axioms reduction_square
end Model

end Reduction

end GeometryMap
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer

