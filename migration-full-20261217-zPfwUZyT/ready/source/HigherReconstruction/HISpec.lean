import HigherReconstruction.HILift
import HigherReconstruction.HICutEnd

/-!
# The actual matrix-factorization specialization is onto with kernel exactly tA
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


abbrev fibreMap (φ : Stable (Local.BaseRing c) M ≃ₐ[K] Disk.Quot c) :
    Disk.Quot c →ₐ[K] Stable (centralRing K) U.surface.Coker :=
  MF.Even.spec (actual K) (U.markedEven φ) U.reducedEven

theorem fibreMap_apply (φ : Stable (Local.BaseRing c) M ≃ₐ[K] Disk.Quot c) (z : U.mf.ZE K) :
    U.fibreMap φ ((U.markedEven φ).classes.q z) =
      Ideal.Quotient.mk (freeIdeal (centralRing K) U.surface.Coker)
        (U.zeroFrame.act ((U.mf.cut (actual K)).flip.cycles z)) :=
  MF.Even.spec_apply (actual K) (U.markedEven φ) U.reducedEven z

theorem fibreMap_kernel (h : Matches s φ) (a : Disk.Quot c) :
    U.fibreMap φ a = 0 ↔ ∃ b : Disk.Quot c, a = (Disk.t : Base K) • b := by
  have h₀ : (U.markedEven φ).classes.q (U.mf.time (actual K)) =
      algebraMap (Base K) (Disk.Quot c) Disk.t := U.marked_time φ h
  rw [fibreMap,MF.Even.spec_kernel (actual K) _ _ h₀]
  exact exists_congr fun b => by rw [Algebra.smul_def,eq_comm]

theorem fibreMap_onto (q : U.actualCut) (out : Result c M) (h : Matches s φ)
    (p : Presented D) : Function.Surjective (U.fibreMap φ) := by
  intro b
  obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective b
  obtain ⟨z,hz⟩ := U.lift_cycles q out h p b
  exact ⟨(U.markedEven φ).classes.q z,by rw [U.fibreMap_apply,hz]⟩

#print axioms fibreMap_apply
#print axioms fibreMap_kernel
#print axioms fibreMap_onto
end Model

end Reduction

end GeometryMap
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer

