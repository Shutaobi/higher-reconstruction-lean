import HigherReconstruction.DiagonalBRTVLiteralConeIdentityDifferential31
import HigherReconstruction.DiagonalBRTVNativeTestConnectingClass31

/-! The actual lift of the original native cone identity, with
boundary witness exactly zero in degree -1. The attached equation
uses the native grade transport before adding. No class is used. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2
open HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
universe u v
variable {k : Type u} [Field k] {A : Type v} [CommRing A] (φ : k →+* A) {f : A}
variable (Q T : Factor A f) {g : Matrix T.size.idx Q.size.idx A}
  (h : g ∈ Q.size.entries T.size A 0) (hg : T.D*g=g*Q.D)
private abbrev literalConeIdLiftNativeTable31 (φ : k →+* A) (f : A) := (literal φ f).dg
local notation "L₀" => literalConeIdLiftNativeTable31 φ f
local notation "C₀" => (ULift.up (Factor.literalConeFactor31 Q T g h hg) : Label f)
local notation "t₀" => literalConeTest31 φ Q T h hg
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

def literalConeActualIdLift31 : NativeTestIdConeLift31 (t₀) := by
  let z := literalConeIdReadRows31 φ Q T h hg
  refine ⟨⟨z,literalConeIdReadRows_d31 φ Q T h hg⟩,0,?_⟩
  have hz : ((t₀).check (C₀)).app 0 z = (L₀).id (C₀) :=
    literalConeIdReadRows_check31 φ Q T h hg
  have hb := literalConeIdBoundaryZero31 φ Q T h hg
  exact (congrArg (fun y : ((L₀).hom (C₀) (C₀)).X 0 =>
    ((t₀).check (C₀)).app 0 z + y) hb).trans ((add_zero _).trans hz)

#print axioms literalConeActualIdLift31
end HigherReconstruction.PointRecovery.Morita.Z2
end
