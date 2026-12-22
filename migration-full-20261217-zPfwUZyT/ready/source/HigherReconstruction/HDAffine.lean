import HigherReconstruction.GKRestrict
import HigherReconstruction.HBAtlas

/-!
# The six affine labels after both scalar extensions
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

section
variable {R A B : Type u} [CommRing R] [Ring A] [Ring B] [Algebra R A]
    {b : Weyl.Vec R}

theorem frames (T : Extending.Extended b A) (a : A →+* B) :
    (∀ i j, a (T.E i) * a (T.E j) = if i=j then a (T.E i) else 0) ∧
    a (T.E none) + ∑ i : V, a (T.E (some i)) = 1 := by
  constructor
  · intro i j
    rw [←map_mul,T.ortho]
    split <;> simp
  · rw [←map_sum,←map_add,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,
      Fin.sum_univ_succ,Fin.sum_univ_succ]
    simp only [Finset.univ_eq_empty,Finset.sum_empty,add_zero]
    simp only [←add_assoc]
    have h := congrArg a T.one
    rw [map_one] at h
    simp only [←add_assoc] at h
    exact h
end

variable [Algebra (Cartan K) (Base K)]
    {Λ E : Type u} [Ring Λ] [Ring E] [Algebra (Cartan K) Λ] [Algebra (Cartan K) E]
    [Algebra (Surface c) (Specialized K Λ)] [Algebra (Surface c) (Specialized K E)]
    {N : ℕ → Type u} [∀ n, AddCommGroup (N n)] [∀ n, Module (Cartan K) (N n)]
    [∀ n, Module (Surface c) (Base K ⊗[Cartan K] N n)]
    {j : Specialized K Λ →ₐ[Surface c] Specialized K E}
    {g₀ : Specialized K E →ₗ[Surface c] (Base K ⊗[Cartan K] N 0)}
    {g : ∀ n, (Base K ⊗[Cartan K] N n) →ₗ[Surface c] (Base K ⊗[Cartan K] N (n+1))}
    {T : Extending.Extended (MvPolynomial.X : Weyl.Vec (Cartan K)) Λ}
    {s : Symbols (Stable (Local.BaseRing c) M)}

def restrictAll (j : Specialized K Λ →ₐ[Surface c] Specialized K E) :
    Λ →+* (base (Local.BaseRing c) j).range :=
  (base (Local.BaseRing c) j).rangeRestrict.toRingHom.comp
    ((inc (Surface c) (Local.BaseRing c) (Specialized K Λ)).toRingHom.comp
      (inc (Cartan K) (Base K) Λ).toRingHom)

theorem on_vertex (x : Λ) :
    restrictAll j x = (base (Local.BaseRing c) j).rangeRestrict (both c x) := rfl

#print axioms frames
#print axioms on_vertex

end Reduction

end GeometryMap
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer

