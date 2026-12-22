import HigherReconstruction.HBVertex
import HigherReconstruction.GNOutcome

/-!
# The geometric pushforward atlas with the same six affine labels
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

variable {Λ E : Type u} [Ring Λ] [Ring E] [Algebra (Surface c) Λ] [Algebra (Surface c) E]
    {G : ℕ → Type u} [∀ n, AddCommGroup (G n)] [∀ n, Module (Surface c) (G n)]
    {i : Λ →ₐ[Surface c] E} {d₀ : E →ₗ[Surface c] G 0}
    {d : ∀ n, G n →ₗ[Surface c] G (n+1)}
    {v : Option V → GermTensor c Λ} {w : Edge → GermTensor c Λ}
    {s : Symbols (Stable (Local.BaseRing c) M)}



omit [Module K M] [IsScalarTower K (Local.BaseRing c) M] in
theorem pushed_atlas (ac : Completed (Local.BaseRing c) i d₀ d)
    (g : ProperGerm i d₀ d v w s)
    (ortho : ∀ a b, v a * v b = if a=b then v a else 0)
    (one : v none + ∑ j : V, v (some j) = 1) :
    ∃ D : Time.Atlas (Local.BaseRing c) (base (Local.BaseRing c) i).range M,
      (∀ a, D.v a = (base (Local.BaseRing c) i).rangeRestrict (v a)) ∧
      ∀ j, s.vertex j = Ideal.Quotient.mk (freeIdeal (Local.BaseRing c) M) (D.mark j) := by
  obtain ⟨fin,_,F,H,u,j,⟨du⟩,hj,off,hfree,hs⟩ := g
  let ι := base (Local.BaseRing c) i
  have h := Cech.retyped ac
  letI : Module.IsReflexive (Local.BaseRing c) ι.range := Cech.reflexive h du
  letI := (Cech.summand h du j (Local.evaluate u) (Local.column_split u j hj)).1
  have bij := (Local.pair c).push_bijective j (Local.column_injective ι u j hj) u
    (Zariski.on_principal off _ (Local.read_y c))
    (Zariski.on_principal off _ (Local.read_z c)).2
  let D : Time.Atlas (Local.BaseRing c) ι.range M := {
    u := AlgEquiv.ofBijective u bij
    v := fun a => ι.rangeRestrict (v a)
    ortho := by
      intro a b
      rw [←map_mul,ortho]
      split <;> simp
    total := by rw [←map_sum,←map_add,one,map_one]
    free := hfree }
  exact ⟨D,fun _ => rfl,fun a => by rw [hs];rfl⟩

#print axioms pushed_atlas

end Reduction

end GeometryMap
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer

