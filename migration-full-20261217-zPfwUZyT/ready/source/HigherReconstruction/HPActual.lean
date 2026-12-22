import HigherReconstruction.HNUnit
import HigherReconstruction.HPFixed

/-!
# The literal special map and exact sequence on the two marked cohomology rings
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

abbrev bigEven := b.U.markedEven b.φ

abbrev Y := b.bigEven.fold

abbrev ρ : Fold.Special b.Y b.X :=
  MF.Models.special (actual K) b.bigEven.models b.even.models

def les : b.ρ.Realizes (Disk.parameter c) :=
  MF.Models.realization (actual K) b.bigEven.models b.even.models
    (b.U.marked_time b.φ b.match_disk)

theorem onto : Function.Surjective b.ρ.f := b.reads.1

theorem at_second : b.ρ.f (Disk.second c) = D.E 1 := b.reads.2.2.1 1

theorem kernel (y : Disk.Quot c) : b.ρ.f y = 0 ↔ ∃ z, y = (Disk.t : Base K) • z :=
  b.reads.2.1 y

#print axioms les
#print axioms onto
#print axioms at_second
#print axioms kernel
end MarkedComparison

end Reduction

end GeometryMap
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer

