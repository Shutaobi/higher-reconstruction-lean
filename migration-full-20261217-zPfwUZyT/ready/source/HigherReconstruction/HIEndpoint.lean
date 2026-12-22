import HigherReconstruction.HIOrdinary
import HigherReconstruction.HDEndpoint

/-!
# One actual chain-level comparison on both fibres, with five simultaneous labels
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

open HigherReconstruction.D5Contact.Formal.Geometry.Fibre
open HigherReconstruction.D5Contact.Formal.Geometry.Fibre.FibreLift
attribute [local instance] MF.scalars
variable {s : Symbols (Stable (Local.BaseRing c) M)}
    {φ : Stable (Local.BaseRing c) M ≃ₐ[K] Disk.Quot c}
    {P : Type u} [Ring P] [Algebra K P] {D : Diagram (0 : Weyl.Vec K) P}

variable [Module (S K) M] [IsScalarTower (S K) (Local.BaseRing c) M]
open Chart

variable {A : V → Type u} [∀ i, AddCommGroup (A i)] [∀ i, Module (centralRing K) (A i)]


theorem SurfaceData.both_fibres (h : SurfaceData s A) (orb : Orbit K A) (p : Presented D) :
    ∃ (U : Model c M) (φ : Stable (Local.BaseRing c) M ≃ₐ[K] Disk.Quot c) (q : U.actualCut)
      (θ : Stable (centralRing K) U.surface.Coker ≃ₐ[K] P)
      (e : U.surface.Coker ≃ₗ[centralRing K] (∀ i, A i)) (z : V → U.mf.ZE K),
      Matches s φ ∧ Wired s U q A ∧ U.Reads φ D θ ∧
      Nonempty (U.reduced.Shift K) ∧
      (∀ i, (U.markedEven φ).classes.q (z i) = Disk.vertex (Weyl.diskArc c) i) ∧
      (∀ i, (U.reducedEven.transport θ).classes.q
        ((U.mf.cut (actual K)).flip.cycles (z i)) = D.E i) ∧
      ∀ (i : V) (y : U.surface.Coker) (j : V),
        e (U.zeroFrame.act ((U.mf.cut (actual K)).flip.cycles (z i)) y) j =
        if j=i then e y j else 0 := by
  obtain ⟨U,φ,q,e,z,m,w,_,odd,hz,kz⟩ := h.models orb
  obtain ⟨θ,read⟩ := U.identifies q (after_deletion h.forget).1 m p
  refine ⟨U,φ,q,θ,e,z,m,w,read,odd,hz,fun i => ?_,kz⟩
  have hv := read.2.2.1 i
  rw [←hz,MF.Even.spec_apply] at hv
  exact hv

#print axioms SurfaceData.both_fibres

end Reduction

end GeometryMap
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer

