import HigherReconstruction.HDGerm
import HigherReconstruction.HDChart

/-!
# Before specializing the cochain modules to the Cartan chart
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

attribute [local instance] Fibre.MF.scalars
variable {A : V → Type u} [∀ i, AddCommGroup (A i)] [∀ i, Module (centralRing K) (A i)]

variable {Λ E : Type u} [Ring Λ] [Ring E] [Algebra (Surface c) Λ] [Algebra (Surface c) E]
    {G : ℕ → Type u} [∀ n, AddCommGroup (G n)] [∀ n, Module (Surface c) (G n)]
    {i : Λ →ₐ[Surface c] E} {d₀ : E →ₗ[Surface c] G 0}
    {d : ∀ n, G n →ₗ[Surface c] G (n+1)}
    {v : Option V → GermTensor c Λ} {w : Edge → GermTensor c Λ}
    {s : Symbols (Stable (Local.BaseRing c) M)}


variable [Module (S K) M] [IsScalarTower (S K) (Local.BaseRing c) M]
omit [Module K M] [IsScalarTower K (Local.BaseRing c) M]

theorem completed_wires (U : Model c M) (q : U.actualCut)
    (ac : Completed (Local.BaseRing c) i d₀ d)
    (germ : ProperGerm i d₀ d v w s)
    (ortho : ∀ a b, v a * v b = if a=b then v a else 0)
    (one : v none + ∑ j : V, v (some j) = 1)
    (z : Time.Central (N:=fun n => Local.BaseRing c ⊗[Surface c] G n)
      (Local.time c) (base (Local.BaseRing c) i).range.val.toLinearMap
      (d₀.baseChange (Local.BaseRing c)) (fun n => (d n).baseChange (Local.BaseRing c)))
    (surface : OnColumns (K:=K) (c:=c) (d₀.baseChange (Local.BaseRing c))
      (fun j => base (Local.BaseRing c) i (v j)) A) : Wired s U q A := by
  obtain ⟨D,hD,hs⟩ := pushed_atlas ac germ ortho one
  exact on_range (K:=K) (c:=c) (M:=M) (A:=A) (s:=s)
    (Γ:=GermTensor c Λ) (P:=GermTensor c E) (v:=v)
    (N:=fun n => Local.BaseRing c ⊗[Surface c] G n)
    (i:=base (Local.BaseRing c) i) (d₀:=d₀.baseChange (Local.BaseRing c))
    (d:=fun n => (d n).baseChange (Local.BaseRing c)) U q D hD z hs surface

#print axioms completed_wires

end Reduction

end GeometryMap
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer

