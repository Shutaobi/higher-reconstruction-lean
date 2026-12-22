import HigherReconstruction.HDFibre
import HigherReconstruction.HDProject
import HigherReconstruction.HDShift

/-!
# From the completed pullback to the five true projected summands and an odd unit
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



theorem SurfaceData.models (h : SurfaceData s A) (orb : Orbit K A) :
    ∃ (U : Model c M) (φ : Stable (Local.BaseRing c) M ≃ₐ[K] Disk.Quot c) (q : U.actualCut)
      (e : U.surface.Coker ≃ₗ[centralRing K] (∀ i, A i)) (z : V → U.mf.ZE K),
      Matches s φ ∧ Wired s U q A ∧ Permuted K U.surface.Coker ∧
      Nonempty (U.reduced.Shift K) ∧
      (∀ i, (U.markedEven φ).classes.q (z i) = Disk.vertex (Weyl.diskArc c) i) ∧
      ∀ (i : V) (y : U.surface.Coker) (j : V),
        e (U.zeroFrame.act ((U.mf.cut (Fibre.actual K)).flip.cycles (z i)) y) j =
        if j=i then e y j else 0 := by
  obtain ⟨U,φ,q,m,_⟩ := marked_models h.forget
  have w := h.wired U q
  obtain ⟨e,z,hz,kz⟩ := w.projectors m
  exact ⟨U,φ,q,e,z,m,w,w.permuted orb,w.odd orb,hz,kz⟩

#print axioms SurfaceData.models

end Reduction

end GeometryMap
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer

