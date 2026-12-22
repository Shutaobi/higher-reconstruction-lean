import HigherReconstruction.HDMarks

/-!
# Five componentwise McKay identifications suffice for the marked surface decomposition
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
    {i : Γ →ₐ[Local.BaseRing c] P} {d₀ : P →ₗ[Local.BaseRing c] N 0}
    {d : ∀ n, N n →ₗ[Local.BaseRing c] N (n+1)}

variable [Module (S K) M] [IsScalarTower (S K) (Local.BaseRing c) M]
    {s : Symbols (Stable (Local.BaseRing c) M)}
    {U : Model c M} {q : U.actualCut}
open Chart
omit [Module K M] [IsScalarTower K (Local.BaseRing c) M]


theorem wires (U : Model c M) (q : U.actualCut) (D : Time.Atlas (Local.BaseRing c) Γ M)
    (a : Time.Central (Local.time c) i.toLinearMap d₀ d)
    (hs : ∀ j, s.vertex j = Ideal.Quotient.mk (freeIdeal (Local.BaseRing c) M) (D.mark j))
    (cols : OnColumns d₀ (fun k => i (D.v k)) A) : Wired s U q A := by
  letI : ∀ j, Module (centralRing K) (D.Piece (Local.time c) i d₀ j) :=
    D.pieceScalars (timeMap c) i d₀
  obtain ⟨e,_,he⟩ := U.sections_on_fibre q D a
  let w : ∀ j, D.Piece (Local.time c) i d₀ j ≃ₗ[centralRing K] A j :=
    fun j => Classical.choice (cols j)
  refine ⟨e.trans (LinearEquiv.piCongrRight w),D.mark,hs,fun x j k => ?_⟩
  change w k (e (U.over q (D.mark j x)) k) = if k=j then w k (e (U.over q x) k) else 0
  rw [he]
  split <;> simp

#print axioms wires

end Reduction

end GeometryMap
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer

