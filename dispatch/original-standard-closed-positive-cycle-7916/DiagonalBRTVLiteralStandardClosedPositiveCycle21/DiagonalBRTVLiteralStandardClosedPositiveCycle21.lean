import HigherReconstruction.DiagonalBRTVLiteralStandardConeOfClosed21
import HigherReconstruction.DiagonalBRTVLiteralConePositiveProjection31

/-! For the exact closed arrow of the original standard cone
closure, use the original Test and its actual connecting class.
Postcompose by the same signed-suspension identity. This yields
the actual positive degree-zero cycle on the very same block cone,
without a quotient/triangle comparison hypothesis. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2
open DiagonalClasses (cls)
open HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
universe u v
variable {k : Type u} [Field k] {A : Type v} [CommRing A] (φ : k →+* A) {f : A}
private abbrev literalStandardClosedPositiveTable21 (φ : k →+* A) (f : A) := (literal φ f).dg
local notation "L₀" => literalStandardClosedPositiveTable21 φ f
variable {Q T : Label f}
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 150000

def literalStandardClosedPositiveCycle21 (a : (L₀).ZMap Q T 0) :
    (L₀).ZMap (literalStandardConeOfClosed21 φ a) (ULift.up (Factor.literalSuspendFactor31 Q.down)) 0 :=
  literalConeShiftProj31 φ Q.down T.down
    (literalClosedMatrix_mem21 φ a) (literalClosedMatrix_comm21 φ a)

theorem literalStandardClosedPositive_connectingClass21 (a : (L₀).ZMap Q T 0) :
    (L₀).comp literalSignedSuspensionPostDegree31
      (cls ((L₀).hom Q (ULift.up (Factor.literalSuspendFactor31 Q.down))) (-1)
        (literalSuspendFromIdentityCycle21 φ Q.down))
      (actualNativeTestConnectingClass31 (literalStandardTestOfClosed21 φ a)
        (literalStandardTestOfClosed_represents21 φ a)) =
    cls ((L₀).hom (literalStandardConeOfClosed21 φ a) (ULift.up (Factor.literalSuspendFactor31 Q.down))) 0
      (literalStandardClosedPositiveCycle21 φ a) := by
  rcases Q with ⟨q⟩
  rcases T with ⟨t⟩
  exact literalConeShiftProj_connectingClass31 φ q t
    (literalClosedMatrix_mem21 φ a) (literalClosedMatrix_comm21 φ a)

#print axioms literalStandardClosedPositiveCycle21
#print axioms literalStandardClosedPositive_connectingClass21
end HigherReconstruction.PointRecovery.Morita.Z2
end
