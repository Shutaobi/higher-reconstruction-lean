import HigherReconstruction.HISpec
import HigherReconstruction.HGFactor

/-!
# The marked surface ordinary algebra is the literal special preprojective presentation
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
namespace Model
variable (U : Model c M)


def Reads (φ : Stable (Local.BaseRing c) M ≃ₐ[K] Disk.Quot c)
    (D : Diagram (0 : Weyl.Vec K) P)
    (θ : Stable (centralRing K) U.surface.Coker ≃ₐ[K] P) : Prop :=
  let f := MF.Even.spec (actual K) (U.markedEven φ) (U.reducedEven.transport θ)
  Function.Surjective f ∧
    (∀ a, f a=0 ↔ ∃ b : Disk.Quot c, a=(Disk.t : Base K) • b) ∧
    (∀ i, f (Disk.vertex (Weyl.diskArc c) i) = D.E i) ∧
    ∀ a, f (Disk.standard (Weyl.diskArc c) a) = D.X a

theorem identifies (q : U.actualCut) (out : Result c M) (h : Matches s φ)
    (p : Presented D) : ∃ θ, U.Reads φ D θ := by
  obtain ⟨f,onto,k,e,a⟩ := disk_special c p
  obtain ⟨θ,hθ⟩ := common (U.fibreMap φ) f (U.fibreMap_onto q out h p) onto
    (fun x => (U.fibreMap_kernel h x).trans (k x).symm)
  have g : MF.Even.spec (actual K) (U.markedEven φ) (U.reducedEven.transport θ) = f := by
    apply AlgHom.ext
    intro x
    rw [MF.Even.spec_transport]
    exact hθ _
  exact ⟨θ,by unfold Reads;rw [g];exact ⟨onto,k,e,a⟩⟩

theorem compatible
    {θ : Stable (centralRing K) U.surface.Coker ≃ₐ[K] P}
    (z : U.mf.ZE K) :
    MF.Even.spec (actual K) (U.markedEven φ) (U.reducedEven.transport θ)
      ((U.markedEven φ).classes.q z) =
    θ (Ideal.Quotient.mk (freeIdeal (centralRing K) U.surface.Coker)
      (U.zeroFrame.act ((U.mf.cut (actual K)).flip.cycles z))) := by
  rw [MF.Even.spec_transport]
  exact congrArg θ (U.fibreMap_apply φ z)

#print axioms Reads
#print axioms identifies
#print axioms compatible
end Model

end Reduction

end GeometryMap
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer

