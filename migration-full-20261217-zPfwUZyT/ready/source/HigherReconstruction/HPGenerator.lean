import HigherReconstruction.HPLift

/-!
# The same prescribed corner lift generates the entire odd lattice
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

open Odd
attribute [local instance] Disk.tower Transfer.disk_finite Disk.fibre
namespace MarkedComparison
variable (b : MarkedComparison s A D)

open ResidueDual ResidueDual.Series

def markedSurface (p : Presented D) (hilb : MOV.Hilbert D) : Disk.Surface b.Y where
  P := P
  D := D
  presentation := p
  hilbert := hilb
  U := b.U.reduced.Coh K
  Y := b.X
  ρ := b.ρ
  realization := b.les
  h := b.unit
  odd := b.even.models.labelOdd b.j

theorem generator (p : Presented D) (hilb : MOV.Hilbert D)
    (g : Disk.Splitting c) (ar : Odd.Dual b.Y) :
    ∃ w : b.U.mf.Coh K, Nonempty (OddUnit b.Y (Disk.second c) w) ∧
      b.ρ.r w = b.X.i (D.E 1) * b.unit.val ∧ b.Y.B = b.Y.sandwiches w ∧
      Module.finrank K ((b.Y.sandwiches w).map b.ρ.r.toLinearMap) = 49 := by
  obtain ⟨rank,_,_,row,_⟩ := Disk.generic_comparison g (b.markedSurface p hilb)
  obtain ⟨_,odd,_,comm,_⟩ := b.unit_result p hilb
  exact Disk.fixed_generator p hilb b.les b.onto b.at_second row rank.le b.unit odd comm ar

#print axioms markedSurface
#print axioms generator
end MarkedComparison

end Reduction

end GeometryMap
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer

