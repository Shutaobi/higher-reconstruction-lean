import HigherReconstruction.DiagonalBRTVAdmitShift
import HigherReconstruction.DiagonalBRTVLiteralSuspendIdentityCompose21

/-! The exact checked signed suspension is a genuine degree-one
Shift in the literal H-graded table. The two cohomology arrows come
from its already checked closed identities, not from a selected
abstract shift or from a different Coker model. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2
open DiagonalClasses (cls)
universe u v
variable {k : Type u} [Field k] {A : Type v} [CommRing A] (φ : k →+* A) {f : A}
variable (Q : Factor A f)
private abbrev literalSignedShiftOneTable21 (φ : k →+* A) (f : A) := (literal φ f).dg
local notation "L₀" => literalSignedShiftOneTable21 φ f
local notation "Q₀" => (ULift.up Q : Label f)
local notation "S₀" => (ULift.up (Factor.literalSuspendFactor31 Q) : Label f)
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 155000

theorem literalSignedSuspension_isShiftOne21 : (L₀).Shift S₀ Q₀ 1 := by
  let a := literalSuspendToIdentityCycle21 φ Q
  let b := literalSuspendFromIdentityCycle21 φ Q
  refine ⟨cls ((L₀).hom S₀ Q₀) 1 a,cls ((L₀).hom Q₀ S₀) (-1) b,?_ ,?_⟩
  · exact ((L₀).comp_cls (neg_add_cancel (1:ℤ)) b a).trans
      (congrArg (fun z : (L₀).ZMap S₀ S₀ 0 => cls ((L₀).hom S₀ S₀) 0 z)
        (literalSuspendIdentityCompAtSuspended21 φ Q))
  · exact ((L₀).comp_cls (add_neg_cancel (1:ℤ)) a b).trans
      (congrArg (fun z : (L₀).ZMap Q₀ Q₀ 0 => cls ((L₀).hom Q₀ Q₀) 0 z)
        (literalSuspendIdentityCompAtOriginal21 φ Q))

#print axioms literalSignedSuspension_isShiftOne21
end HigherReconstruction.PointRecovery.Morita.Z2
end
