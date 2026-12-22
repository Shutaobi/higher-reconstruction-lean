import HigherReconstruction.DiagonalBRTVImage
import HigherReconstruction.HHBarCharUpperRetract
noncomputable section
namespace HigherReconstruction.PointRecovery.Projector
open MvPowerSeries FormalDiagonalHessian DiagonalPowerBoxes DiagonalTower DiagonalWeights
open DiagonalRight DiagonalCurved DiagonalRect LaurentEvaluateOne
universe u v
variable {k : Type u} [Field k] {I : Type v} {B : Type} [Fintype B]
    {p : Periodic (R k I)} {n m r : ℤ} {U V L K : Probe (R k I) p}
set_option maxHeartbeats 750000
set_option synthInstance.maxHeartbeats 100000


universe w
variable {M : Type w} [AddCommGroup M] [Module (R k I) M]

variable {x : zeroEnd U}
local notation "S" => Periodic (R k I)

namespace Coordinates
variable (C : Coordinates x) (hx : x ∈ cycles U)

/-- Strict splitting of the original homogeneous cycle, in finite
free graded modules. -/
def retract : Characteristic.Upper.Retract (C.image hx) U where
  inn := ⟨C.join,by
    intro n v hv
    rw [add_zero]
    exact C.join_deg n _ ((C.part_iff n _).mp hv)⟩
  out := ⟨C.take,by
    intro n v hv
    rw [add_zero]
    exact (C.part_iff n _).mpr (C.take_deg n v hv)⟩
  di := by
    apply Subtype.ext
    apply LinearMap.ext
    intro v
    rw [hom_apply]
    exact sub_eq_zero.mpr (C.commute_join hx v).symm
  do' := by
    apply Subtype.ext
    apply LinearMap.ext
    intro v
    rw [hom_apply]
    exact sub_eq_zero.mpr (C.commute_take hx v)
  back := by
    apply Subtype.ext
    apply LinearMap.ext
    intro v
    exact C.back v

theorem realizes : (C.retract hx).proj.val = x.val :=
  LinearMap.ext C.projector

#print axioms retract
#print axioms realizes
end Coordinates

end HigherReconstruction.PointRecovery.Projector
end
