import HigherReconstruction.GNResult
import HigherReconstruction.GNGerm

/-!
# The concrete proper-duality-to-MCM implication on the completed pullback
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
variable {Λ E : Type u} [Ring Λ] [Ring E] [Algebra (Surface c) Λ] [Algebra (Surface c) E]
    {G : ℕ → Type u} [∀ n, AddCommGroup (G n)] [∀ n, Module (Surface c) (G n)]
    {i : Λ →ₐ[Surface c] E} {d₀ : E →ₗ[Surface c] G 0}
    {d : ∀ n, G n →ₗ[Surface c] G (n+1)}
    {v : Option V → GermTensor c Λ} {w : Edge → GermTensor c Λ}
    {s : Symbols (Stable (Local.BaseRing c) M)}


omit [Module K M] [IsScalarTower K (Local.BaseRing c) M] in
theorem from_germ (ac : Completed (Local.BaseRing c) i d₀ d)
    (g : ProperGerm i d₀ d v w s) :
    MCM c (base (Local.BaseRing c) i).range ∧
    AllColumns c (base (Local.BaseRing c) i).range ∧ Result c M := by
  obtain ⟨fin,mck,F,H,u,j,⟨du⟩,hj,off,_,_⟩ := g
  let ι := base (Local.BaseRing c) i
  have h := Cech.retyped ac
  have col := (duality_columns (Cech.sections h) du).2.2.2
  letI : Module.IsReflexive (Local.BaseRing c) ι.range := Cech.reflexive h du
  letI := (Cech.summand h du j (Local.evaluate u) (Local.column_split u j hj)).1
  have bij := (Local.pair c).push_bijective j (Local.column_injective ι u j hj) u
    (Zariski.on_principal off _ (Local.read_y c))
    (Zariski.on_principal off _ (Local.read_z c)).2
  let φ := (AlgEquiv.ofInjective ι h.inject).trans (AlgEquiv.ofBijective u bij)
  have nf := Restriction.nonfree φ.toRingEquiv mck
  obtain ⟨src,out⟩ := end_output u j hj col bij (fun hf => nf inferInstance)
  exact ⟨src,col,out⟩

#print axioms from_germ

end GeometryMap
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer

