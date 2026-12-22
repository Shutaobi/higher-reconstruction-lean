import HigherReconstruction.HGPower
import HigherReconstruction.FZSpecial
import HigherReconstruction.GUFamily

/-!
# The two free-factor powers follow from the finite ordinary presentation alone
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

open HigherReconstruction.D5Contact.Formal.Geometry.Fibre.FibreLift
variable {s : Symbols (Stable (Local.BaseRing c) M)}
    {φ : Stable (Local.BaseRing c) M ≃ₐ[K] Disk.Quot c}
    {P : Type u} [Ring P] [Algebra K P] {D : Diagram (0 : Weyl.Vec K) P}


omit [CharZero K] in
theorem time_smul (m : Matches s φ) (a : Stable (Local.BaseRing c) M) :
    φ (Local.time c • a) = (Disk.t : Base K) • φ a := by
  have h := m.2.2 PowerSeries.X
  rw [scalarAt,Section.axis_X] at h
  have e : Local.time c • a =
      algebraMap (Local.BaseRing c) (Stable (Local.BaseRing c) M) (Local.time c) * a := by
    obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective a
    rfl
  rw [e,map_mul,Algebra.smul_def]
  exact congrArg (fun z => z * φ a) h

theorem null_power (m : Matches s φ) (p : Presented D)
    {r : Local.BaseRing c} (hr : r ∈ IsLocalRing.maximalIdeal (Local.BaseRing c)) :
    NullPower M (Local.time c) r := by
  letI := Length.finite p
  obtain ⟨g,_,gk,_⟩ := disk_special c p
  refine free_power hr (g.comp φ.toAlgHom) (fun a ha => ?_)
  obtain ⟨b,hb⟩ := (gk (φ a)).mp ha
  refine ⟨φ.symm b,φ.injective ?_⟩
  rw [time_smul m,φ.apply_symm_apply,hb]

#print axioms time_smul
#print axioms null_power

end Reduction

end GeometryMap
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer

