import HigherReconstruction.GJData
import HigherReconstruction.GIModel

/-!
# The central surface action descends to any quotient of the disk algebra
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
variable {M : Type u} [AddCommGroup M] [Module (Local.BaseRing c) M]
    [Module K M] [IsScalarTower K (Local.BaseRing c) M]



/-- Descent only uses surjectivity. No independent central action or
scalar identification is supplied on the deleted diagram. -/
theorem induced {L B : Type u} [Ring L] [Ring B] [Algebra (Base K) L] [Algebra (Base K) B]
    [Algebra (Surface c) L] (q : L →ₐ[Base K] B) (h : Function.Surjective q)
    (act : DiskAction c L) :
    ∃ (_ : Algebra (Surface c) B) (q' : L →ₐ[Surface c] B),
      (∀ z, q' z = q z) ∧ DiskAction c B := by
  let a := q.toRingHom.comp (algebraMap (Surface c) L)
  have central (r : Surface c) (x : B) : a r * x = x * a r := by
    obtain ⟨y,rfl⟩ := h x
    change q (algebraMap (Surface c) L r) * q y = q y * q (algebraMap (Surface c) L r)
    rw [←map_mul,←map_mul,Algebra.commutes]
  letI : Algebra (Surface c) B := a.toAlgebra' central
  let q' : L →ₐ[Surface c] B := {q.toRingHom with commutes' := fun _ => rfl}
  refine ⟨inferInstance,q',fun _ => rfl,?_⟩
  intro r
  change q (algebraMap (Surface c) L
    (Ideal.Quotient.mk (Affine.equation c) (MvPolynomial.C r))) = _
  rw [act r,q.commutes]

#print axioms induced

end GeometryMap
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer

