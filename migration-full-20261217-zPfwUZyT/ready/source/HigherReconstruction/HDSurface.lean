import HigherReconstruction.HASpecial
import HigherReconstruction.HDMarks

/-!
# Full affine input plus only five central-column comparisons and coefficient compatibility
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

/-- This extends DataOn only by the action of t on each positive cochain
and literal componentwise McKay comparisons on the surface cochains. -/
def SurfaceData (s : Symbols (Stable (Local.BaseRing c) M)) (A : V → Type u)
    [∀ i, AddCommGroup (A i)] [∀ i, Module (centralRing K) (A i)] : Prop :=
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
    ProperGerm (G:=fun n => Base K ⊗[Cartan K] N n) j g₀ g (both c ∘ T.E) (both c ∘ T.X) s ∧
    (∀ n, Time.Aligned c (N n)) ∧
    OnColumns (K:=K) (c:=c) (g₀.baseChange (Local.BaseRing c))
      (fun i => base (Local.BaseRing c) j (both c (T.E i))) A

#print axioms SurfaceData

end Reduction

end GeometryMap
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer

