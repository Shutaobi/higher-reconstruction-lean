import HigherReconstruction.HDMarks

/-!
# Shift permutation on the surface list as a separate input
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

attribute [local instance] Fibre.MF.scalars
variable {A : V → Type u} [∀ i, AddCommGroup (A i)] [∀ i, Module (centralRing K) (A i)]


/-- This hypothesis only concerns the surface list. Ω(Aᵢ) is stably
the indicated member; no compatible choices on the threefold or
periodic endomorphism complexes are assumed. -/
def Orbit (K : Type u) [Field K] (A : V → Type u)
    [∀ i, AddCommGroup (A i)] [∀ i, Module (centralRing K) (A i)] : Prop :=
  ∃ (B C : V → Type u)
    (_ : ∀ i, AddCommGroup (B i)) (_ : ∀ i, Module (centralRing K) (B i))
    (_ : ∀ i, AddCommGroup (C i)) (_ : ∀ i, Module (centralRing K) (C i))
    (_ : ∀ i, Module.Free (centralRing K) (C i))
    (_ : ∀ i, Module.Finite (centralRing K) (C i))
    (σ : Equiv.Perm V),
    (∀ i, Nonempty (Slice (centralRing K) (B i) (C i) (A i))) ∧
    ∀ i, Nonempty (Fibre.StablePair (centralRing K) (A (σ i)) (B i))

variable [Module (S K) M] [IsScalarTower (S K) (Local.BaseRing c) M]
    {s : Symbols (Stable (Local.BaseRing c) M)}
    {U : Model c M} {q : U.actualCut}
open Chart
omit [Module K M] [IsScalarTower K (Local.BaseRing c) M]


theorem Wired.permuted (p : Wired s U q A) (orb : Orbit K A) :
    Permuted K U.surface.Coker := by
  obtain ⟨e,_⟩ := p
  obtain ⟨B,C,gB,mB,gC,mC,free,finite,σ,h₁,h₂⟩ := orb
  exact ⟨A,B,C,inferInstance,inferInstance,gB,mB,gC,mC,free,finite,σ,⟨e⟩,h₁,h₂⟩

theorem Wired.odd (p : Wired s U q A) (orb : Orbit K A) :
    Nonempty (U.reduced.Shift K) := U.reduced_shift (p.permuted orb)

#print axioms Wired.permuted
#print axioms Wired.odd

end Reduction

end GeometryMap
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer

