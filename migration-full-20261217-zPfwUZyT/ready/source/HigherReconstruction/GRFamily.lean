import HigherReconstruction.GRCentral
import HigherReconstruction.GNComplete

/-!
# From the same geometric input to the ordinary stable algebra and an actual specialization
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
set_option maxHeartbeats 11000000

open FiniteQuotient.Recognition.Periodic
attribute [local instance] local_ring noeth

namespace Reduction

/-- The ambient module structure is fixed by the quotient S→R.
The comparison of Section 8.1 and the matrix factorization of
Section 8.3 use the very same generator M over R. -/
theorem from_geometry {s : Symbols (Stable (Local.BaseRing c) M)}
    (h : DataOn s) :
    letI := Module.compHom M (algebraMap (S K) (Local.BaseRing c))
    letI : IsScalarTower (S K) (Local.BaseRing c) M :=
      IsScalarTower.of_compHom (S K) (Local.BaseRing c) M
    Result c M ∧ Identified s ∧
    ∃ U : Model c M, Nonempty U.actualCut ∧
      Function.Injective (fun x : M => (Fibre.actual K).t • x) ∧
      Function.Injective U.surface.d₁ := by
  letI := Module.compHom M (algebraMap (S K) (Local.BaseRing c))
  letI : IsScalarTower (S K) (Local.BaseRing c) M :=
    IsScalarTower.of_compHom (S K) (Local.BaseRing c) M
  obtain ⟨a,b⟩ := after_deletion h
  obtain ⟨U⟩ := factor a
  exact ⟨a,b,U,U.exists_cut,U.regular_time,U.regular_reduced⟩

#print axioms from_geometry

end Reduction

end GeometryMap
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer

