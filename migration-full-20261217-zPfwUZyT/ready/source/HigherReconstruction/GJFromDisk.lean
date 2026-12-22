import HigherReconstruction.GJData
import HigherReconstruction.GIModel

/-!
# Marked stable identification from the two completed pullback calculations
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


variable {B : Type u} [Ring B] [Algebra (Surface c) B]
    {Λ E : Type u} [Ring Λ] [Ring E] [Algebra (Surface c) Λ] [Algebra (Surface c) E]
    {G : ℕ → Type u} [∀ n, AddCommGroup (G n)] [∀ n, Module (Surface c) (G n)]
    {i : Λ →ₐ[Surface c] E} {d₀ : E →ₗ[Surface c] G 0}
    {d : ∀ n, G n →ₗ[Surface c] G (n+1)}
    {v : Option V → GermTensor c Λ} {w : Edge → GermTensor c Λ}
    {s : Symbols (Stable (Local.BaseRing c) M)}

variable [Algebra (Base K) B] [Algebra K (GermTensor c B)]
  [IsScalarTower K (Local.BaseRing c) (GermTensor c B)]
  {q : Λ →ₐ[Surface c] B} {D : Diagram (Weyl.diskArc c) B}

theorem from_disk (p : Presented D) (action : DiskAction c B)
    (ac : Completed (Local.BaseRing c) i d₀ d)
    (del : QuotientBy (base (Local.BaseRing c) q) (v none))
    (lifts : Lifted q D v w) (g : OnGerm i d₀ d v w s) :
    Identified s := by
  obtain ⟨fin,mck,X,F,H,u,j,⟨du⟩,hj,off,he,rfl⟩ := g
  obtain ⟨_,_,_,_,fm,nf,real⟩ := pushed (u:=u) ac del mck du j hj off he
  exact disk_model (u:=u) p action ac del nf real lifts

#print axioms from_disk
end GeometryMap
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer

