import HigherReconstruction.GKRestrict
import HigherReconstruction.GNGerm

/-!
# Full affine geometry with concrete dual cohomology in every degree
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

open FiniteQuotient.Recognition.Periodic
attribute [local instance] local_ring noeth

/-- No anonymous Ext input. The Čech comparison is against the
specific resolution dual, using Grothendieck duality on the crepant
map. Neither MCM nor the stable comparison is assumed. -/
def DataOn (s : Symbols (Stable (Local.BaseRing c) M)) : Prop :=
  ∃ (_ : Algebra (Cartan K) (Base K)), algebraMap (Cartan K) (Base K) = parameter c ∧
  ∃ (Λ E : Type u) (_ : Ring Λ) (_ : Ring E)
    (_ : Algebra (Cartan K) Λ) (_ : Algebra (Cartan K) E)
    (N : ℕ → Type u) (_ : ∀ n, AddCommGroup (N n)) (_ : ∀ n, Module (Cartan K) (N n))
    (_ : Algebra (Surface c) (Specialized K Λ)) (_ : Algebra (Surface c) (Specialized K E))
    (_ : ∀ n, Module (Surface c) ((Base K) ⊗[Cartan K] N n))
    (i : Λ →ₐ[Cartan K] E) (d₀ : E →ₗ[Cartan K] N 0) (d : ∀ n, N n →ₗ[Cartan K] N (n+1))
    (j : Specialized K Λ →ₐ[Surface c] Specialized K E)
    (g₀ : Specialized K E →ₗ[Surface c] ((Base K) ⊗[Cartan K] N 0))
    (g : ∀ n, ((Base K) ⊗[Cartan K] N n) →ₗ[Surface c] ((Base K) ⊗[Cartan K] N (n+1)))
    (T : Extending.Extended (MvPolynomial.X : Weyl.Vec (Cartan K)) Λ),
    Augmented i.toLinearMap d₀ d ∧ Bounded N ∧ (∀ n, Module.Flat (Cartan K) (N n)) ∧
    Compatible (Base K) i d₀ d j g₀ g ∧
    Extending.Universal T ∧ DiskAction c (Specialized K Λ) ∧
    ProperGerm (G:=fun n => Base K ⊗[Cartan K] N n) j g₀ g (both c ∘ T.E) (both c ∘ T.X) s


#print axioms DataOn

end GeometryMap
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer

