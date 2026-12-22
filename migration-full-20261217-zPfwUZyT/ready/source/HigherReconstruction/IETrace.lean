import HigherReconstruction.GNOutcome

/-!
# Geometric reflexivity of the exact column generator before deletion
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



open FiniteQuotient.Recognition.Periodic
attribute [local instance] local_ring noeth
variable {Λ E : Type u} [Ring Λ] [Ring E] [Algebra (Surface c) Λ] [Algebra (Surface c) E]
    {G : ℕ → Type u} [∀ n, AddCommGroup (G n)] [∀ n, Module (Surface c) (G n)]
    {i : Λ →ₐ[Surface c] E} {d₀ : E →ₗ[Surface c] G 0}
    {d : ∀ n, G n →ₗ[Surface c] G (n+1)}
    {v : Option V → GermTensor c Λ} {w : Edge → GermTensor c Λ}
    {s : Symbols (Stable (Local.BaseRing c) M)}


omit [Module K M] [IsScalarTower K (Local.BaseRing c) M] in
theorem reflexive_germ (ac : Completed (Local.BaseRing c) i d₀ d)
    (g : ProperGerm i d₀ d v w s) :
    Module.IsReflexive (Local.BaseRing c) (Local.BaseRing c × M) := by
  obtain ⟨fin,_,F,H,u,j,⟨du⟩,hj,_⟩ := g
  have h := Cech.retyped ac
  exact (Cech.summand h du j (Local.evaluate u) (Local.column_split u j hj)).2

#print axioms reflexive_germ

end GeometryMap
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer

