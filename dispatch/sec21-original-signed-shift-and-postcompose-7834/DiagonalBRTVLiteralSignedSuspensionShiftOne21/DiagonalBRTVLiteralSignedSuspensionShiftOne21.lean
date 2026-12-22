import HigherReconstruction.DiagonalBRTVShiftFromClosedInversePair21
import HigherReconstruction.DiagonalBRTVLiteralSuspendIdentityCompose21

/-! Apply the typed cohomology projection to the two physical
original signed identity cycles and their two actual compositions.
No cohomology projection is computed in the large literal model
during this application, and no alternative shift is chosen. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2
universe u v
variable {k : Type u} [Field k] {A : Type v} [CommRing A] (φ : k →+* A) {f : A}
variable (Q : Factor A f)
private abbrev literalSignedShiftOneTable21 (φ : k →+* A) (f : A) := (literal φ f).dg
local notation "L₀" => literalSignedShiftOneTable21 φ f
local notation "Q₀" => (ULift.up Q : Label f)
local notation "S₀" => (ULift.up (Factor.literalSuspendFactor31 Q) : Label f)
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 155000

theorem literalSignedSuspension_isShiftOne21 : (L₀).Shift S₀ Q₀ 1 :=
  Table.shift_of_closedInversePair21 (L₀) (X := Q₀) (Y := S₀) 1
    (literalSuspendToIdentityCycle21 φ Q) (literalSuspendFromIdentityCycle21 φ Q)
    (literalSuspendIdentityCompAtSuspended21 φ Q) (literalSuspendIdentityCompAtOriginal21 φ Q)

#print axioms literalSignedSuspension_isShiftOne21
end HigherReconstruction.PointRecovery.Morita.Z2
end
