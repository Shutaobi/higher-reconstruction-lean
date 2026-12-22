import HigherReconstruction.D5GeoCechStages

/-! Assemble SurfaceData along the same finite cover and its given chart
restrictions; the higher exactness input is about this very augmented complex. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.GeometryMap.Reduction
open Edge Disk GenericDoubleRoot Singular Affine Cech BalancedModel
open FiniteQuotient FiniteQuotient.Standard FiniteQuotient.Recognition.Periodic
open scoped TensorProduct
attribute [local instance] Disk.Ordered.scalars local_ring noeth Fibre.MF.scalars
universe u
variable {K : Type u} [Field K] [CharZero K] {c : K}
  {M : Type u} [AddCommGroup M] [Module (Local.BaseRing c) M]
  [Module K M] [IsScalarTower K (Local.BaseRing c) M]
variable [Algebra (Cartan K) (Base K)]
  {m : ℕ} {Λ : Type u} [Ring Λ] [Algebra (Cartan K) Λ]
  {E F : Finset (Fin m) → Type u}
  [∀ s, Ring (E s)] [∀ s, Algebra (Cartan K) (E s)]
  [∀ s, AddCommGroup (F s)] [∀ s, Module (Cartan K) (F s)]
variable (β : ∀ s, (Base K ⊗[Cartan K] E s) ≃ₗ[Cartan K] F s)
  (R : StrictRestrictions (B:=Cartan K) (E:=E))
  (read : ∀ s : Intersection m 0, Λ →ₐ[Cartan K] E s.val)
local notation "S₀" => Slots E 0
local notation "P" => (fun n : ℕ => Cech.Slots E (n+1))
variable
  [Algebra (Surface c) (Specialized K Λ)] [Algebra (Surface c) (Specialized K (Cech.Slots E 0))]
  [∀ n, Module (Surface c) (Base K ⊗[Cartan K] Cech.Slots E (n+1))]
  [∀ n, IsScalarTower (Base K) (Surface c) (Base K ⊗[Cartan K] Cech.Slots E (n+1))]
  (j : Specialized K Λ →ₐ[Surface c] Specialized K (Cech.Slots E 0))
  (g₀ : Specialized K (Cech.Slots E 0) →ₗ[Surface c] (Base K ⊗[Cartan K] Cech.Slots E 1))
  (g : ∀ n, (Base K ⊗[Cartan K] Cech.Slots E (n+1)) →ₗ[Surface c] (Base K ⊗[Cartan K] Cech.Slots E (n+2)))

set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 6000
include β in
omit [Module K M] [IsScalarTower K (Local.BaseRing c) M] in
theorem surface_of_cover
    (s : Symbols (Stable (Local.BaseRing c) M)) (A : V → Type u)
    [∀ i, AddCommGroup (A i)] [∀ i, Module (centralRing K) (A i)]
    (mark : algebraMap (Cartan K) (Base K) = parameter c)
    (flat : ∀ t : Finset (Fin m), t.Nonempty → Module.Flat (Cartan K) (E t))
    (exact : Augmented (augmentationAlg E read).toLinearMap (Cech.delta R.edges 0)
      (fun n => Cech.delta R.edges (n+1)))
    (r' : Restrictions (B:=Cartan K) F)
    (faces : ∀ t (i : Face t) (a : Base K) x, β t (a ⊗ₜ R.edges t i x) =
      r' t i (β (t.erase i.val) (a ⊗ₜ x)))
    (o : ObservesFaceSums β read j g₀ g r')
    (T : Extending.Extended (MvPolynomial.X : Weyl.Vec (Cartan K)) Λ)
    (u : Extending.Universal T) (disk : DiskAction c (Specialized K Λ))
    (proper : ProperGerm (G:=fun n => Base K ⊗[Cartan K] P n)
      j g₀ g (both c ∘ T.E) (both c ∘ T.X) s)
    (columns : OnColumns (K:=K) (c:=c) (g₀.baseChange (Local.BaseRing c))
      (fun i => base (Local.BaseRing c) j (both c (T.E i))) A) :
    SurfaceData s A := by
  refine ⟨inferInstance,mark,Λ,S₀,inferInstance,inferInstance,inferInstance,inferInstance,
    P,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    augmentationAlg E read,Cech.delta R.edges 0,(fun n => Cech.delta R.edges (n+1)),j,g₀,g,T,
    exact,positive_bounded m E,positive_flat (Cartan K) m E flat,
    compatible_cover β R read j g₀ g r' faces o,u,disk,proper,?_,columns⟩
  exact fun n => Time.align (c:=c) (P n)

#print axioms surface_of_cover
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.GeometryMap.Reduction
