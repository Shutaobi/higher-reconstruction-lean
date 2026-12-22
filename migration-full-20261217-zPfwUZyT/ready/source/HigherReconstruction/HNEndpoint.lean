import HigherReconstruction.HNCompare
import HigherReconstruction.HNUnit
import HigherReconstruction.D5GeoSurfaceShift

/-!
# §8.3: the marked odd unit fixes the actual bivalent vertex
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

theorem SurfaceData.labelled_shift (h : SurfaceData s A) (a : McKayClass K A)
    (p : Presented D) (hilb : MOV.Hilbert D) :
    ∃ b : MarkedComparison s A D,
      MOV.Arm b.σ ∧
      b.unit.val ∈ b.X.B ∧
      (∀ i, b.unit.val * b.X.i (D.E i) = b.X.i (D.E (b.σ i)) * b.unit.val) ∧
      b.X.i (D.E 1) * b.unit.val = b.unit.val * b.X.i (D.E 1) ∧
      (∀ y ∈ b.X.B, ∃ r : P, b.X.i r * b.unit.val = y) ∧
      Nonempty (Odd.OddUnit b.X (D.E 1) (b.X.i (D.E 1) * b.unit.val)) ∧
      ∀ i, Module.finrank K (MOV.row D i) = MOV.sizes i := by
  obtain ⟨b⟩ := h.marked_comparison a p
  obtain ⟨arm,odd,move,comm,gen⟩ := b.unit_result p hilb
  refine ⟨b,arm,odd,move,comm,gen,
    ⟨b.X.specialUnit (D.E 1) (D.idem 1) b.unit odd comm⟩,?_⟩
  letI := Length.finite p
  have one : ∑ i, D.E i=1 := by
    simpa [Fin.sum_univ_succ,add_assoc] using
      (show D.E 0 + D.E 1 + D.E 2 + D.E 3 + D.E 4 = 1 from p.one)
  exact MOV.row_size hilb one

#print axioms SurfaceData.labelled_shift

end Reduction

end GeometryMap
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer

