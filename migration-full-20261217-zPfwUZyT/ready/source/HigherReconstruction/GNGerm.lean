import HigherReconstruction.GNDual
import HigherReconstruction.GJData

/-!
# The geometric input with Grothendieck duality evaluated on the actual cohomology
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

/-- These are geometric inputs on the completed pullback. The proper
pushforward of the endomorphism bundle is finite; the central fibre
has the McKay marking. Proper duality is given *only* with the actual
dual cochains, not as global self-duality. The push map is given on
sections, with a column and its geometric restriction to smooth stalks.
No inverse to the push map, stable quotient or nonfreeness is an input. -/
def ProperGerm (i : Λ →ₐ[Surface c] E)
    (d₀ : E →ₗ[Surface c] G 0) (d : ∀ n, G n →ₗ[Surface c] G (n+1))
    (v : Option V → GermTensor c Λ) (w : Edge → GermTensor c Λ)
    (s : Symbols (Stable (Local.BaseRing c) M)) : Prop :=
  ∃ (_ : Module.Finite (Local.BaseRing c) (base (Local.BaseRing c) i).range),
  Restriction.McKay v ∧
  ∃ (F : Trace.Frame (Local.BaseRing c) (GermTensor c E))
    (H : ∀ n, Trace.Frame (Local.BaseRing c) (Local.BaseRing c ⊗[Surface c] G n))
    (u : (base (Local.BaseRing c) i).range →ₐ[Local.BaseRing c]
      Module.End (Local.BaseRing c) (Local.BaseRing c × M))
    (j : (Local.BaseRing c × M) →ₗ[Local.BaseRing c] (base (Local.BaseRing c) i).range),
    Nonempty (Proper F H (base (Local.BaseRing c) i).range
      (d₀.baseChange (Local.BaseRing c)) (fun n => (d n).baseChange (Local.BaseRing c))) ∧
    (∀ x, u (j x) (1,0) = x) ∧ Zariski.Off c u.toLinearMap ∧
    u ((base (Local.BaseRing c) i).rangeRestrict (v none)) = (C (Local.BaseRing c) M).e ∧
    s = marked u v w


/- Recover the earlier geometric input, no existential family added. -/
omit [Module K M] [IsScalarTower K (Local.BaseRing c) M] in
theorem weaker (h : ProperGerm i d₀ d v w s) : OnGerm i d₀ d v w s := by
  obtain ⟨fin,mck,F,H,u,j,du,hj,off,mark,hs⟩ := h
  exact ⟨fin,mck,fun n => Depth.Trace.cochain (Local.BaseRing c) n
    (base (Local.BaseRing c) i).range,F,H,u,j,du,hj,off,mark,hs⟩

#print axioms ProperGerm
#print axioms weaker

end GeometryMap
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer

