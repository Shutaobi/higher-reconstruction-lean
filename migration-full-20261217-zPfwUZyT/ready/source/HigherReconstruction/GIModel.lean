import HigherReconstruction.GISymbols

/-!
# A marked geometric disk model with the full coefficient action and jet comparison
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

variable [CharZero K] {B : Type u} [Ring B] [Algebra (Base K) B] [Algebra (Surface c) B]
    [Algebra K (GermTensor c B)] [IsScalarTower K (Local.BaseRing c) (GermTensor c B)]
    {M : Type u} [AddCommGroup M] [Module (Local.BaseRing c) M] [Module K M]
    [IsScalarTower K (Local.BaseRing c) M]
    {Λ E : Type u} [Ring Λ] [Ring E] [Algebra (Surface c) Λ] [Algebra (Surface c) E]
    {i : Λ →ₐ[Surface c] E} {q : Λ →ₐ[Surface c] B}
    {u : (base (Local.BaseRing c) i).range →ₐ[Local.BaseRing c]
      Module.End (Local.BaseRing c) (Local.BaseRing c × M)}


variable {D : Diagram (Weyl.diskArc c) B} {v : Option V → GermTensor c Λ} {w : Edge → GermTensor c Λ}

def Lifted (q : Λ →ₐ[Surface c] B) (D : Diagram (Weyl.diskArc c) B)
    (v : Option V → GermTensor c Λ) (w : Edge → GermTensor c Λ) : Prop :=
  (∀ a, base (Local.BaseRing c) q (v (some a)) = (1:Local.BaseRing c) ⊗ₜ[Surface c] D.E a) ∧
  (∀ a, base (Local.BaseRing c) q (w a) = (1:Local.BaseRing c) ⊗ₜ[Surface c] D.X a)

theorem disk_model [Module.Finite (Local.BaseRing c) M]
    [Module.Finite (Local.BaseRing c) (base (Local.BaseRing c) i).range]
    {G : ℕ → Type u} [∀ n, AddCommGroup (G n)] [∀ n, Module (Surface c) (G n)]
    {d₀ : E →ₗ[Surface c] G 0} {d : ∀ n, G n →ₗ[Surface c] G (n+1)}
    (p : Presented D) (action : DiskAction c B)
    (ac : Completed (Local.BaseRing c) i d₀ d)
    (del : QuotientBy (base (Local.BaseRing c) q) (v none))
    (nf : ¬Module.Free (Local.BaseRing c) M)
    (h : Ordinary.Realizes K (base (Local.BaseRing c) i) (base (Local.BaseRing c) q) u)
    (lifts : Lifted q D v w) :
    ∃ φ : Stable (Local.BaseRing c) M ≃ₐ[K] Disk.Quot c, Matches (marked u v w) φ := by
  obtain ⟨φ,Φ,hΦ,_,hx⟩ := stable_series p action ac del nf h
  have f (x : GermTensor c Λ) : φ (image u x) = Φ (base (Local.BaseRing c) q x) := by
    rw [←AlgEquiv.eq_symm_apply,hx];rfl
  refine ⟨φ,?_,?_,?_⟩
  · intro a
    exact (f (v (some a))).trans (by rw [lifts.1,hΦ,p.toSeries_e])
  · intro a
    exact (f (w a)).trans (by rw [lifts.2,hΦ,p.toSeries_a])
  · intro r
    rw [scalarAt,←image_scalar u,f,AlgHom.commutes,central action,hΦ,AlgHom.commutes]

end GeometryMap
#print axioms GeometryMap.disk_model
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer

