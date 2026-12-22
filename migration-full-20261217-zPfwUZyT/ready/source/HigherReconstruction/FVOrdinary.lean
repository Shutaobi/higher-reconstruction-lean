import HigherReconstruction.FVSeries
import HigherReconstruction.FVNonzero

/-!
# A representative-level stable identification, not merely equality of dimensions
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer
open Edge Disk GenericDoubleRoot Singular Affine
open scoped TensorProduct
attribute [local instance] Disk.Ordered.scalars
universe u
variable {K : Type u} [Field K] {c : K}


set_option synthInstance.maxHeartbeats 750000
set_option maxHeartbeats 2100000
open FiniteQuotient FiniteQuotient.Standard Cech BalancedModel

variable [CharZero K] {B : Type u} [Ring B] [Algebra (Base K) B] [Algebra (Surface c) B]
    [Algebra K (GermTensor c B)] [IsScalarTower K (Local.BaseRing c) (GermTensor c B)]
    {D : Diagram (Weyl.diskArc c) B}
    {M : Type u} [AddCommGroup M] [Module (Local.BaseRing c) M] [Module K M]
    [IsScalarTower K (Local.BaseRing c) M] [Module.Finite (Local.BaseRing c) M]
    {Λ E : Type u} [Ring Λ] [Ring E] [Algebra (Surface c) Λ] [Algebra (Surface c) E]
    {G : ℕ → Type u} [∀ n, AddCommGroup (G n)] [∀ n, Module (Surface c) (G n)]
    {i : Λ →ₐ[Surface c] E} {d₀ : E →ₗ[Surface c] G 0}
    {d : ∀ n, G n →ₗ[Surface c] G (n+1)} {q : Λ →ₐ[Surface c] B} {e : GermTensor c Λ}
    [Module.Finite (Local.BaseRing c) (base (Local.BaseRing c) i).range]
    {u : (base (Local.BaseRing c) i).range →ₐ[Local.BaseRing c]
      Module.End (Local.BaseRing c) (Local.BaseRing c × M)}

theorem stable_series (p : Presented D) (action : DiskAction c B)
    (ac : Completed (Local.BaseRing c) i d₀ d)
    (del : QuotientBy (base (Local.BaseRing c) q) e)
    (nf : ¬Module.Free (Local.BaseRing c) M)
    (h : Ordinary.Realizes K (base (Local.BaseRing c) i) (base (Local.BaseRing c) q) u) :
    ∃ (φ : Stable (Local.BaseRing c) M ≃ₐ[K] Disk.Quot c)
      (Φ : GermTensor c B ≃ₐ[K] Disk.Quot c),
      (∀ x : B, Φ ((1:Local.BaseRing c) ⊗ₜ[Surface c] x) = p.toSeries (ideal K) x) ∧
      Matched (ideal K) (Disk.Quot c) (maximal c) (GermTensor c B) 13 Φ.toRingEquiv ∧
      ∀ x : GermTensor c Λ, φ.symm (Φ (base (Local.BaseRing c) q x)) =
        Ideal.Quotient.mk (freeIdeal (Local.BaseRing c) M)
          (clip (u ((base (Local.BaseRing c) i).rangeRestrict x))) := by
  obtain ⟨f,hf⟩ := h
  letI := local_ring c
  letI := nonzero_stable nf
  letI : Nontrivial (GermTensor c B) := f.injective.nontrivial
  letI := finite_deletion ac del
  obtain ⟨Φ,hΦ,cont⟩ := formal_series p action
  refine ⟨f.trans Φ,Φ,hΦ,cont,fun x => ?_⟩
  rw [AlgEquiv.symm_trans_apply,AlgEquiv.symm_apply_apply,hf]

#print axioms stable_series
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer

