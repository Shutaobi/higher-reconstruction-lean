import HigherReconstruction.DiagonalBRTVLiteralStandardClosedPositiveCycle21
import HigherReconstruction.DiagonalBRTVActualOriginalPeriodicNativeTest31

/-! The third arrow in the actual original frozen periodic model
has the same degree-zero positive value after postcomposition with
the original signed shift identity. This is the same Test and the same
connecting class, prior to both Coker legs and any stable comparison. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2
open DiagonalClasses (cls)
open HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
universe u
variable {k A : Type u} [Field k] [CommRing A] (φ : k →+* A) {f : A}
private abbrev literalStandardClosedPeriodicPositiveTable21 (φ : k →+* A) (f : A) :=
  (literal φ f).dg
local notation "L₀" => literalStandardClosedPeriodicPositiveTable21 φ f
local notation "C₀" => actualNativeTestPeriodicCat31 (L₀)
local notation "gr" => actualNativeTestPeriodicGrade31 (L₀)
variable {Q T : Label f} (a : (L₀).ZMap Q T 0)
local notation "Z₀" => literalStandardConeOfClosed21 φ a
local notation "S₀" => (ULift.up (Factor.literalSuspendFactor31 Q.down) : Label f)
local notation "δ₀" => actualNativeTestConnectingClass31 (literalStandardTestOfClosed21 φ a)
  (literalStandardTestOfClosed_represents21 φ a)
local notation "σ₀" => cls ((L₀).hom Q (S₀)) (-1) (literalSuspendFromIdentityCycle21 φ Q.down)
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

theorem literalStandardClosedPeriodic_connectingToPositive21 :
    (C₀).post (gr Q (S₀) (-1) (σ₀)).property (Z₀) (0+1) 0
        (show ((0:ℤ)+1)+(-1)=0 by decide) (gr (Z₀) Q (0+1) (δ₀)) =
      gr (Z₀) (S₀) 0 (Table.degreeZero (literalStandardClosedPositiveCycle21 φ a)) :=
  (actualNativeTestPeriodicGrade_post31 (L₀) (show ((0:ℤ)+1)+(-1)=0 by decide) (δ₀) (σ₀)).trans
    (congrArg (fun x : (L₀).Hom (Z₀) (S₀) 0 => gr (Z₀) (S₀) 0 x)
      (literalStandardClosedPositive_connectingClass21 φ a))

#print axioms literalStandardClosedPeriodic_connectingToPositive21
end HigherReconstruction.PointRecovery.Morita.Z2
end
