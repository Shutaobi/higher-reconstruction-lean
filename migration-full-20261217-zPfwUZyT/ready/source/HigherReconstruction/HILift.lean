import HigherReconstruction.HIParameter
import HigherReconstruction.HGSemi

/-!
# All endomorphisms of the actual surface MF cokernel lift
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


theorem lift_endo (q : U.actualCut) (out : Result c M) (h : Matches s φ) (p : Presented D)
    (b : Module.End (centralRing K) U.surface.Coker) :
    ∃ a : Module.End (Local.BaseRing c) M, ∀ m, U.over q (a m)=b (U.over q m) := by
  letI : Module.Finite (Local.BaseRing c) M := out.1
  have hx := Local.in_maximal c (Local.dy c) (by simp)
  have hy := Local.in_maximal c (Local.dz c) (by simp)
  exact end_lift hx hy out.2.2.1.1.1 out.2.2.2.2.1.1.1
    (null_power h p hx) (null_power h p hy)
    (U.over q) (U.over_onto q) (U.over_kernel q) b

theorem lift_cycles (q : U.actualCut) (out : Result c M) (h : Matches s φ) (p : Presented D)
    (b : Module.End (centralRing K) U.surface.Coker) :
    ∃ z : U.mf.ZE K, U.zeroFrame.act ((U.mf.cut (actual K)).flip.cycles z)=b := by
  obtain ⟨a,ha⟩ := U.lift_endo q out h p b
  obtain ⟨z,hz⟩ := U.frame.full K a
  refine ⟨z,LinearMap.ext fun y => ?_⟩
  obtain ⟨m,rfl⟩ := U.over_onto q y
  rw [←U.over_action,hz,ha]

#print axioms lift_endo
#print axioms lift_cycles
end Model

end Reduction

end GeometryMap
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer

