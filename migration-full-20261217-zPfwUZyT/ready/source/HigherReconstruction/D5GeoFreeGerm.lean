import HigherReconstruction.D5GeoFreeColumn
import HigherReconstruction.GNComplete
/-! The completed push map carries the extending idempotent to the
specified free column. Apply basicness before taking any quotient. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry
namespace Moment
namespace Transfer
open Edge Disk GenericDoubleRoot Singular Affine
open scoped TensorProduct
attribute [local instance] Disk.Ordered.scalars
universe u
variable {K : Type u} [Field K] {c : K}
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000
open FiniteQuotient FiniteQuotient.Standard Cech BalancedModel
namespace GeometryMap
variable [CharZero K] {M : Type u} [AddCommGroup M] [Module (Local.BaseRing c) M]
open FiniteQuotient.Recognition.Periodic
attribute [local instance] local_ring noeth

variable {Λ E : Type u} [Ring Λ] [Ring E] [Algebra (Surface c) Λ] [Algebra (Surface c) E]
    {G : ℕ → Type u} [∀ n, AddCommGroup (G n)] [∀ n, Module (Surface c) (G n)]
    {i : Λ →ₐ[Surface c] E} {d₀ : E →ₗ[Surface c] G 0}
    {d : ∀ n, G n →ₗ[Surface c] G (n+1)}
    {v : Option V → GermTensor c Λ} {w : Edge → GermTensor c Λ}
    {s : Symbols (Stable (Local.BaseRing c) M)}

theorem no_free_germ (ac : Completed (Local.BaseRing c) i d₀ d)
    (g : ProperGerm i d₀ d v w s) (full : Restriction.completeFrame v) :
    IsEmpty (Corner (Local.BaseRing c) M) := by
  obtain ⟨fin,mck,F,H,u,j,⟨du⟩,hj,off,mark,_⟩ := g
  let ι := base (Local.BaseRing c) i
  have h := Cech.retyped ac
  letI : Module.IsReflexive (Local.BaseRing c) ι.range := Cech.reflexive h du
  letI := (Cech.summand h du j (Local.evaluate u) (Local.column_split u j hj)).1
  have bij := (Local.pair c).push_bijective j (Local.column_injective ι u j hj) u
    (Zariski.on_principal off _ (Local.read_y c))
    (Zariski.on_principal off _ (Local.read_z c)).2
  let φ := (AlgEquiv.ofInjective ι h.inject).trans (AlgEquiv.ofBijective u bij)
  exact Restriction.no_free_column (Restriction.basic_frame mck) full φ.toRingEquiv mark

end GeometryMap
end Transfer
end Moment
end HigherReconstruction.D5Contact.Formal.Geometry
