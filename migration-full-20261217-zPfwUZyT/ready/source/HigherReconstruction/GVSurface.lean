import HigherReconstruction.GVPermute
import HigherReconstruction.GUBridge

/-!
# Surface shift from a permutation of five actual summands modulo free factors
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

/-- A statement entirely over the surface ring, requiring neither a
matrix factorization nor a chain map. The intended specialization
takes the five nonfree indecomposable McKay modules. -/
def Permuted (K : Type u) [Field K] (L : Type u)
    [AddCommGroup L] [Module (centralRing K) L] : Prop :=
  ∃ (A B C : Fin 5 → Type u) (_ : ∀ i, AddCommGroup (A i))
    (_ : ∀ i, Module (centralRing K) (A i))
    (_ : ∀ i, AddCommGroup (B i)) (_ : ∀ i, Module (centralRing K) (B i))
    (_ : ∀ i, AddCommGroup (C i)) (_ : ∀ i, Module (centralRing K) (C i))
    (_ : ∀ i, Module.Free (centralRing K) (C i))
    (_ : ∀ i, Module.Finite (centralRing K) (C i))
    (σ : Equiv.Perm (Fin 5)),
    Nonempty (L ≃ₗ[centralRing K] (∀ i, A i)) ∧
    (∀ i, Nonempty (Slice (centralRing K) (B i) (C i) (A i))) ∧
    ∀ i, Nonempty (Fibre.StablePair (centralRing K) (A (σ i)) (B i))

omit [CharZero K] in
theorem Permuted.fixed {L : Type u} [AddCommGroup L] [Module (centralRing K) L]
    (x : Permuted K L) : Fibre.SyzygyFixed (centralRing K) L := by
  obtain ⟨A,B,C,gA,mA,gB,mB,gC,mC,free,finite,σ,⟨e⟩,p,w⟩ := x
  exact Fibre.StablePair.permuted e σ (fun i => Classical.choice (p i))
    (fun i => Classical.choice (w i))


variable [Module (S K) M] [IsScalarTower (S K) (Local.BaseRing c) M]
open Chart
namespace Model
variable (U : Model c M)

omit [Module K M] [IsScalarTower K (Local.BaseRing c) M]


theorem reduced_shift (x : Permuted K U.surface.Coker) : Nonempty (U.reduced.Shift K) := by
  have h : Nonempty (U.surface.Shift K) := U.zeroFrame.odd_unit K x.fixed
  exact U.reduced.shift_untag K (Fibre.specialise c) h

#print axioms Permuted.fixed
#print axioms reduced_shift
end Model

end Reduction

end GeometryMap
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer

