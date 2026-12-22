import HigherReconstruction.FVCartan
import HigherReconstruction.GIModel

/-!
# Tracking the marked generators through both base changes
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


variable [Algebra (Cartan K) (Base K)]
    {Λ A : Type u} [Ring Λ] [Ring A] [Algebra (Cartan K) Λ] [Algebra (Cartan K) A]
    [Algebra (Surface c) (Specialized K Λ)] [Algebra (Surface c) (Specialized K A)]

def both (c : K) [Algebra (Surface c) (Specialized K Λ)] (x : Λ) :
    GermTensor c (Specialized K Λ) :=
  (1 : Local.BaseRing c) ⊗ₜ[Surface c] ((1 : Base K) ⊗ₜ[Cartan K] x)

variable {q : Λ →ₐ[Cartan K] A} {q' : Specialized K Λ →ₐ[Surface c] Specialized K A}
  (eq : ∀ x, q' x = base (Base K) q x)

include eq in
theorem on_both (x : Λ) :
    base (Local.BaseRing c) q' (both c x) = both c (q x) := by
  rw [both,base_tmul,eq,base_tmul]
  rfl

include eq in
theorem lifting (align : algebraMap (Cartan K) (Base K) = parameter c)
    {D : Diagram (MvPolynomial.X : Weyl.Vec (Cartan K)) A}
    {v : Option V → Λ} {w : Edge → Λ}
    (hv : ∀ j, q (v (some j)) = D.E j) (hw : ∀ a, q (w a) = D.X a) :
    Lifted q' (specialize (disk_parameters align) D) (both c ∘ v) (both c ∘ w) := by
  constructor
  · intro j
    rw [Function.comp_apply,on_both eq,hv]
    rfl
  · intro a
    rw [Function.comp_apply,on_both eq,hw]
    rfl

#print axioms lifting
end GeometryMap
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer

