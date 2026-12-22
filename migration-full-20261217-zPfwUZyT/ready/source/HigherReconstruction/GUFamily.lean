import HigherReconstruction.GUBridge
import HigherReconstruction.GRFamily

/-!
# Same geometric data yield the marked even model, its time action, and exact surface reduction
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

theorem marked_models {s : Symbols (Stable (Local.BaseRing c) M)} (h : DataOn s) :
    ∃ (U : Model c M) (φ : Stable (Local.BaseRing c) M ≃ₐ[K] Disk.Quot c)
      (q : U.actualCut),
      Matches s φ ∧
      (∀ z : U.mf.ZE K,
        (U.markedEven φ).classes.q ((U.mf.times (Fibre.actual K)).flip.cycles z) =
          algebraMap (Base K) (Disk.Quot c) Disk.t * (U.markedEven φ).classes.q z) ∧
      Function.Surjective (U.over q) ∧
      (∀ x, U.over q x = 0 ↔ ∃ y, Local.time c • y = x) ∧
      ∀ z : U.mf.ZE K, ∃ (a : Module.End (Local.BaseRing c) M)
        (b : Module.End (centralRing K) U.surface.Coker),
      (U.markedEven φ).classes.q z =
        φ (Ideal.Quotient.mk (freeIdeal (Local.BaseRing c) M) a) ∧
      U.reducedEven.classes.q ((U.mf.cut (Fibre.actual K)).flip.cycles z) =
        Ideal.Quotient.mk (freeIdeal (centralRing K) U.surface.Coker) b ∧
      ∀ x, U.over q (a x) = b (U.over q x) := by
  obtain ⟨r,φ,lab⟩ := after_deletion h
  obtain ⟨U⟩ := factor r
  obtain ⟨q⟩ := U.exists_cut
  exact ⟨U,φ,q,lab,U.marked_times φ lab,U.over_onto q,U.over_kernel q,U.reduction_square φ q⟩

#print axioms marked_models

end Reduction

end GeometryMap
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer

