import HigherReconstruction.HOReflect
import HigherReconstruction.HNEndpoint

/-!
# D₅ exact label action: 1,2,3 fixed and the two short leaves interchanged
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

theorem SurfaceData.exact_marks (h : SurfaceData s A) (a : McKayClass K A)
    (p : Presented D) (hilb : MOV.Hilbert D) (r : K) (hr : r*r = -1) :
    ∃ b : MarkedComparison s A D,
      (∀ i, b.σ i = MOV.reflect i) ∧ b.unit.val ∈ b.X.B ∧
      (∀ i, b.unit.val * b.X.i (D.E i) = b.X.i (D.E (MOV.reflect i)) * b.unit.val) ∧
      b.X.i (D.E 1) * b.unit.val = b.unit.val * b.X.i (D.E 1) ∧
      (∀ y ∈ b.X.B, ∃ v : P, b.X.i v * b.unit.val = y) ∧
      Nonempty (Odd.OddUnit b.X (D.E 1) (b.X.i (D.E 1) * b.unit.val)) := by
  obtain ⟨b,arm,odd,move,comm,gen,corner,_⟩ := h.labelled_shift a p hilb
  have q := spin_exchange a r hr b.omega arm
  refine ⟨b,q,odd,fun i => ?_,comm,gen,corner⟩
  rw [←q]
  exact move i

#print axioms SurfaceData.exact_marks

end Reduction

end GeometryMap
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer

