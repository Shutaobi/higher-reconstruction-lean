import HigherReconstruction.HNSurface
import HigherReconstruction.HIEndpoint

/-!
# All markings and actual matrix homotopies on one comparison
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

/-- A *conclusion*, not extra geometric data. The same cycles z lift
the disk vertices, cut to the marked preprojective vertices, and
act as the projectors onto the named ordinary McKay summands. -/
structure MarkedComparison (s : Symbols (Stable (Local.BaseRing c) M))
    (A : V → Type u) [∀ i, AddCommGroup (A i)] [∀ i, Module (centralRing K) (A i)]
    (D : Diagram (0 : Weyl.Vec K) P) where
  U : Model c M
  φ : Stable (Local.BaseRing c) M ≃ₐ[K] Disk.Quot c
  q : U.actualCut
  θ : Stable (centralRing K) U.surface.Coker ≃ₐ[K] P
  e : U.surface.Coker ≃ₗ[centralRing K] (∀ i, A i)
  z : V → U.mf.ZE K
  match_disk : Matches s φ
  wires : Wired s U q A
  reads : U.Reads φ D θ
  disk : ∀ i, (U.markedEven φ).classes.q (z i) = Disk.vertex (Weyl.diskArc c) i
  middle : ∀ i, (U.reducedEven.transport θ).classes.q
    ((U.mf.cut (actual K)).flip.cycles (z i)) = D.E i
  projects : ∀ i v j, e (U.zeroFrame.act ((U.mf.cut (actual K)).flip.cycles (z i)) v) j =
    if j=i then e v j else 0
  σ : Equiv.Perm V
  inv : Function.Involutive σ
  omega : Action (centralRing K) A σ
  j : U.reduced.Shift K
  conjugation : U.reduced.Marked (fun i => (U.mf.cut (actual K)).flip.cycles (z i)) σ j

#print axioms MarkedComparison

end Reduction

end GeometryMap
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer

