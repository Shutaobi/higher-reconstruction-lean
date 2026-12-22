import HigherReconstruction.GGZariski
import HigherReconstruction.GHNonfree
import HigherReconstruction.FVOrdinary

/-!
# Trace duality, the Jacobian open and the McKay frame imply nonfree stable comparison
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



variable [CharZero K] {B : Type u} [Ring B] [Algebra (Surface c) B]
    [Algebra K (GermTensor c B)] [IsScalarTower K (Local.BaseRing c) (GermTensor c B)]
    {M : Type u} [AddCommGroup M] [Module (Local.BaseRing c) M] [Module K M]
    [IsScalarTower K (Local.BaseRing c) M]
    {Λ E : Type u} [Ring Λ] [Ring E] [Algebra (Surface c) Λ] [Algebra (Surface c) E]
    {G : ℕ → Type u} [∀ n, AddCommGroup (G n)] [∀ n, Module (Surface c) (G n)]
    {i : Λ →ₐ[Surface c] E} {d₀ : E →ₗ[Surface c] G 0}
    {d : ∀ n, G n →ₗ[Surface c] G (n+1)} {q : Λ →ₐ[Surface c] B} {e : GermTensor c Λ}
    [Module.Finite (Local.BaseRing c) (base (Local.BaseRing c) i).range]
    {u : (base (Local.BaseRing c) i).range →ₐ[Local.BaseRing c]
      Module.End (Local.BaseRing c) (Local.BaseRing c × M)}


theorem pushed
    (ac : Completed (Local.BaseRing c) i d₀ d)
    (del : QuotientBy (base (Local.BaseRing c) q) e)
    {v : Option V → GermTensor c Λ} (restricted : Restriction.McKay v)
    {ExtPositive : ℕ → Type u}
    {F : Trace.Frame (Local.BaseRing c) (GermTensor c E)}
    {H : ∀ n, Trace.Frame (Local.BaseRing c) (Local.BaseRing c ⊗[Surface c] G n)}
    (du : Trace.ProperDuality F H (base (Local.BaseRing c) i).range ExtPositive
      (d₀.baseChange (Local.BaseRing c)) (fun n => (d n).baseChange (Local.BaseRing c)))
    (j : (Local.BaseRing c × M) →ₗ[Local.BaseRing c] (base (Local.BaseRing c) i).range)
    (hj : ∀ x, u (j x) (1,0) = x)
    (off : Zariski.Off c u.toLinearMap)
    (he : u ((base (Local.BaseRing c) i).rangeRestrict e) = (C (Local.BaseRing c) M).e) :
    (∀ n, Subsingleton (ExtPositive n)) ∧
    Module.IsReflexive (Local.BaseRing c) (base (Local.BaseRing c) i).range ∧
    Module.IsReflexive (Local.BaseRing c) (Local.BaseRing c × M) ∧
    Function.Bijective u ∧ Module.Finite (Local.BaseRing c) M ∧
    ¬Module.Free (Local.BaseRing c) M ∧
    Ordinary.Realizes K (base (Local.BaseRing c) i) (base (Local.BaseRing c) q) u := by
  have h := retyped ac
  obtain ⟨_,van,rf,⟨fin,rm⟩,bij,real⟩ := Ordinary.finish K
    (M:=M) (P:=fun n => Local.BaseRing c ⊗[Surface c] G n)
    (i:=base (Local.BaseRing c) i) (u:=u) (j:=j)
    h du hj (Local.pair c)
    (Zariski.on_principal off _ (Local.read_y c))
    (Zariski.on_principal off _ (Local.read_z c)) del he
  letI := local_ring c
  let ι := base (Local.BaseRing c) i
  let φ := (AlgEquiv.ofInjective ι h.inject).trans (AlgEquiv.ofBijective u bij)
  have nf := Restriction.nonfree φ.toRingEquiv restricted
  have fm := Module.Finite.of_surjective (LinearMap.snd (Local.BaseRing c) (Local.BaseRing c) M)
    (fun x => ⟨(0,x),rfl⟩)
  exact ⟨van,rf,rm,bij,fm,fun hf => nf inferInstance,real⟩

#print axioms pushed
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer

