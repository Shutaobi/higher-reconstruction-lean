import HigherReconstruction.HDMarks

/-!
# Chain representatives of all five projectors are compatible after specialization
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

variable [Module (S K) M] [IsScalarTower (S K) (Local.BaseRing c) M]
    {s : Symbols (Stable (Local.BaseRing c) M)}
    {U : Model c M} {q : U.actualCut}
open Chart



theorem Wired.projectors (p : Wired s U q A)
    {φ : Stable (Local.BaseRing c) M ≃ₐ[K] Disk.Quot c} (h : Matches s φ) :
    ∃ (e : U.surface.Coker ≃ₗ[centralRing K] (∀ i, A i)) (z : V → U.mf.ZE K),
      (∀ i, (U.markedEven φ).classes.q (z i) = Disk.vertex (Weyl.diskArc c) i) ∧
      ∀ (i : V) (y : U.surface.Coker) (j : V),
        e (U.zeroFrame.act ((U.mf.cut (Fibre.actual K)).flip.cycles (z i)) y) j =
        if j=i then e y j else 0 := by
  obtain ⟨e,m,hm,he⟩ := p
  choose z hz using fun i => U.frame.full K (m i)
  refine ⟨e,z,fun i => ?_,fun i y j => ?_⟩
  · rw [U.marked_class,hz,←hm,h.1 i]
  · obtain ⟨x,rfl⟩ := U.over_onto q y
    rw [←U.over_action,hz,he]

#print axioms Wired.projectors

end Reduction

end GeometryMap
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer

