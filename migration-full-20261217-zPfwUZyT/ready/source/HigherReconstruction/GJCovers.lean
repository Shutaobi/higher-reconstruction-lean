import HigherReconstruction.GJData
import HigherReconstruction.GJLabels

/-!
# The precise geometric and Čech inputs before any base change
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

/-- Input for the marked, completed disk. The Cartan action is the
prescribed one, not an extra linear change of simple roots. The first
complex is *before* tensor with K[[t]]: boundedness and flatness refer
to the finite affine Čech cover of the smooth simultaneous family.
Exactness after tensor, completed exactness and the stable comparison
are not fields. The algebra named A here is the universal deletion
before any tensor, not the deformed algebra on the completed disk.
The identification of that deletion by generators and relations
is at this stage the deleted affine presentation input. -/
def Realized (s : Symbols (Stable (Local.BaseRing c) M)) : Prop :=
  ∃ (_ : Algebra (Cartan K) (Base K)), algebraMap (Cartan K) (Base K) = parameter c ∧
  ∃ (Λ E A : Type u) (_ : Ring Λ) (_ : Ring E) (_ : Ring A)
    (_ : Algebra (Cartan K) Λ) (_ : Algebra (Cartan K) E) (_ : Algebra (Cartan K) A)
    (N : ℕ → Type u) (_ : ∀ n, AddCommGroup (N n)) (_ : ∀ n, Module (Cartan K) (N n))
    (_ : Algebra (Surface c) (Specialized K Λ)) (_ : Algebra (Surface c) (Specialized K E))
    (_ : ∀ n, Module (Surface c) ((Base K) ⊗[Cartan K] N n))
    (_ : Algebra (Surface c) (Specialized K A))
    (_ : Algebra K (GermTensor c (Specialized K A)))
    (_ : IsScalarTower K (Local.BaseRing c) (GermTensor c (Specialized K A)))
    (i : Λ →ₐ[Cartan K] E) (d₀ : E →ₗ[Cartan K] N 0) (d : ∀ n, N n →ₗ[Cartan K] N (n+1))
    (j : Specialized K Λ →ₐ[Surface c] Specialized K E)
    (g₀ : Specialized K E →ₗ[Surface c] ((Base K) ⊗[Cartan K] N 0))
    (g : ∀ n, ((Base K) ⊗[Cartan K] N n) →ₗ[Surface c] ((Base K) ⊗[Cartan K] N (n+1)))
    (q : Λ →ₐ[Cartan K] A) (q' : Specialized K Λ →ₐ[Surface c] Specialized K A)
    (D : Diagram (MvPolynomial.X : Weyl.Vec (Cartan K)) A)
    (v : Option V → Λ) (w : Edge → Λ),
    Augmented i.toLinearMap d₀ d ∧ Bounded N ∧ (∀ n, Module.Flat (Cartan K) (N n)) ∧
    Compatible (Base K) i d₀ d j g₀ g ∧ QuotientBy q (v none) ∧
    (∀ z, q' z = base (Base K) q z) ∧
    Presented D ∧ DiskAction c (Specialized K A) ∧
    (∀ a,q (v (some a)) = D.E a) ∧ (∀ a,q (w a) = D.X a) ∧
    OnGerm (G:=fun n => Base K ⊗[Cartan K] N n) j g₀ g (both c ∘ v) (both c ∘ w) s

#print axioms Realized

end GeometryMap
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer

