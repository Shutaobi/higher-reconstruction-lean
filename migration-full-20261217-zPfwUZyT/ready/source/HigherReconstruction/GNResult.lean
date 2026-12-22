import HigherReconstruction.GNRegular

/-!
# MCM on the geometric endomorphism ring, its generator and all nonzero summands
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



open FiniteQuotient.Recognition.Periodic
attribute [local instance] local_ring noeth

/-- No NCCR global-dimension claim is bundled into this result. -/
def Result (c : K) (M : Type u) [AddCommGroup M] [Module (Local.BaseRing c) M] : Prop :=
  Module.Finite (Local.BaseRing c) M ∧ ¬Module.Free (Local.BaseRing c) M ∧
  MCM c M ∧ MCM c (Local.BaseRing c × M) ∧
  MCM c (Module.End (Local.BaseRing c) (Local.BaseRing c × M)) ∧
  AllColumns c (Module.End (Local.BaseRing c) (Local.BaseRing c × M))

omit [Module K M] [IsScalarTower K (Local.BaseRing c) M] in
theorem end_output {Γ : Type u} [Ring Γ] [Algebra (Local.BaseRing c) Γ]
    [Module.Finite (Local.BaseRing c) Γ]
    (u : Γ →ₐ[Local.BaseRing c] Module.End (Local.BaseRing c) (Local.BaseRing c × M))
    (j : (Local.BaseRing c × M) →ₗ[Local.BaseRing c] Γ)
    (hj : ∀ t, u (j t) (1,0) = t)
    (all : AllColumns c Γ)
    (bij : Function.Bijective u) (nf : ¬Module.Free (Local.BaseRing c) M) :
    MCM c Γ ∧ Result c M := by
  have hp := Local.column_split u j hj
  obtain ⟨src,gen,m⟩ := depth_all all j (Local.evaluate u) hp nf
  let φ := (AlgEquiv.ofBijective u bij).toLinearEquiv
  have finite := Module.Finite.of_surjective ((LinearMap.snd (Local.BaseRing c)
      (Local.BaseRing c) M).comp (Local.evaluate u))
    (fun x => ⟨j (0,x),congrArg (LinearMap.snd (Local.BaseRing c) (Local.BaseRing c) M)
      (LinearMap.congr_fun hp (0,x))⟩)
  refine ⟨src,finite,nf,m,gen,
    all _ φ.symm.toLinearMap φ.toLinearMap (LinearMap.ext φ.apply_symm_apply),?_⟩
  intro T _ _ _ i p split
  refine all T (φ.symm.toLinearMap.comp i) (p.comp φ.toLinearMap) ?_
  apply LinearMap.ext
  intro t
  change p (φ (φ.symm (i t))) = t
  rw [φ.apply_symm_apply]
  exact LinearMap.congr_fun split t

#print axioms end_output

end GeometryMap
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer

