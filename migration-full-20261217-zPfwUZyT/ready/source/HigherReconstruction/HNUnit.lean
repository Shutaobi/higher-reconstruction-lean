import HigherReconstruction.HNData
import HigherReconstruction.HMUnit

/-!
# An actual odd unit on the folded cohomology of the reduced complex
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
set_option maxHeartbeats 5500000


open FiniteQuotient.Recognition.Periodic
attribute [local instance] local_ring noeth

namespace Reduction

open HigherReconstruction.D5Contact.Formal.Geometry.Fibre
open HigherReconstruction.D5Contact.Formal.Geometry.Fibre.FibreLift
attribute [local instance] MF.scalars
variable {s : Symbols (Stable (Local.BaseRing c) M)}
    {φ : Stable (Local.BaseRing c) M ≃ₐ[K] Disk.Quot c}
    {P : Type u} [Ring P] [Algebra K P] {D : Diagram (0 : Weyl.Vec K) P}

variable [Module (S K) M] [IsScalarTower (S K) (Local.BaseRing c) M]
open Chart

variable {A : V → Type u} [∀ i, AddCommGroup (A i)] [∀ i, Module (centralRing K) (A i)]

open Fibre.McKay

namespace MarkedComparison
variable (b : MarkedComparison s A D)

abbrev even := b.U.reducedEven.transport b.θ

abbrev X := b.even.fold

abbrev unit := b.even.models.labelUnit b.j

/-- Literal (not inner-adjusted) conjugation and bivalent fixed point.
The orientation chosen for the odd unit is b in the pair (a,b). -/
theorem unit_result (p : Presented D) (h : MOV.Hilbert D) :
    MOV.Arm b.σ ∧ b.unit.val ∈ b.X.B ∧
      (∀ i, b.unit.val * b.X.i (D.E i) = b.X.i (D.E (b.σ i)) * b.unit.val) ∧
      b.X.i (D.E 1) * b.unit.val = b.unit.val * b.X.i (D.E 1) ∧
      ∀ y ∈ b.X.B, ∃ a : P, b.X.i a * b.unit.val = y :=
  MOV.marked_unit b.even.models p h b.j b.conjugation b.middle

#print axioms unit_result
end MarkedComparison

end Reduction

end GeometryMap
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer

