import HigherReconstruction.HDCarry

/-!
# Transport the comparison along the literal range inclusion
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

variable {Γ P : Type u} [Ring Γ] [Algebra (Local.BaseRing c) Γ]
    [Ring P] [Algebra (Local.BaseRing c) P]
    {N : ℕ → Type u} [∀ n, AddCommGroup (N n)] [∀ n, Module (Local.BaseRing c) (N n)]
    {i : Γ →ₐ[Local.BaseRing c] P} {v : Option V → Γ}
    {d₀ : P →ₗ[Local.BaseRing c] N 0}
    {d : ∀ n, N n →ₗ[Local.BaseRing c] N (n+1)}

variable [Module (S K) M] [IsScalarTower (S K) (Local.BaseRing c) M]
    {s : Symbols (Stable (Local.BaseRing c) M)}
    {U : Model c M} {q : U.actualCut}
open Chart
omit [Module K M] [IsScalarTower K (Local.BaseRing c) M]


theorem on_range (U : Model c M) (q : U.actualCut) (D : Time.Atlas (Local.BaseRing c) i.range M)
    (hv : ∀ k, D.v k = i.rangeRestrict (v k))
    (a : Time.Central (Local.time c) i.range.val.toLinearMap d₀ d)
    (hs : ∀ j, s.vertex j = Ideal.Quotient.mk (freeIdeal (Local.BaseRing c) M) (D.mark j))
    (cols : OnColumns (c:=c) d₀ (fun k => i (v k)) A) : Wired s U q A := by
  letI : Ring i.range := Subalgebra.toRing i.range
  refine wires (i:=i.range.val) (d₀:=d₀) (d:=d) (N:=N) U q D a hs ?_
  have eq : (fun k => i.range.val (D.v k)) = (fun k => i (v k)) := by
    funext k
    rw [hv]
    rfl
  rw [eq]
  exact cols

#print axioms on_range

end Reduction

end GeometryMap
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer

