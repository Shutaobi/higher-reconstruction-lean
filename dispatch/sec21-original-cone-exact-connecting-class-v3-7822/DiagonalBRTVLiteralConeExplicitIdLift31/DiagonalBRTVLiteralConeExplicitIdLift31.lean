import HigherReconstruction.DiagonalBRTVLiteralConeActualIdLift31

/-! The actual native connecting class reads the original lower
row of the original standard cone identity. Its separate lift
has already supplied the typed boundary equation. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2
open DiagonalClasses
open HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
universe u v
variable {k : Type u} [Field k] {A : Type v} [CommRing A] (φ : k →+* A) {f : A}
variable (Q T : Factor A f) {g : Matrix T.size.idx Q.size.idx A}
  (h : g ∈ Q.size.entries T.size A 0) (hg : T.D*g=g*Q.D)
private abbrev literalConeConnectingTable31 (φ : k →+* A) (f : A) := (literal φ f).dg
local notation "L₀" => literalConeConnectingTable31 φ f
local notation "Q₀" => (ULift.up Q : Label f)
local notation "C₀" => (ULift.up (Factor.literalConeFactor31 Q T g h hg) : Label f)
local notation "t₀" => literalConeTest31 φ Q T h hg
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

def literalConeConnectingCycle31 : (L₀).ZMap (C₀) (Q₀) (0+1) :=
  actualNativeConeSecondCycle31 (Table.post (C₀) (t₀).f) (literalConeActualIdLift31 φ Q T h hg).x

theorem literalConeConnectingCycle_val31 :
    (literalConeConnectingCycle31 φ Q T h hg).val =
      literalConeRowRight31 φ Q T h hg (C₀) 0 ((L₀).id (C₀)) := rfl

theorem literalConeConnectingClass_exact31 :
    actualNativeTestConnectingClass31 (literalConeTest31 φ Q T h hg)
        (literalConeTest_represents31 φ Q T h hg) =
      cls ((L₀).hom (C₀) (Q₀)) (0+1) (literalConeConnectingCycle31 φ Q T h hg) :=
  actualNativeTestConnectingClass_anyLift31 (literalConeTest31 φ Q T h hg)
    (literalConeTest_represents31 φ Q T h hg) (literalConeActualIdLift31 φ Q T h hg)

#print axioms literalConeConnectingCycle_val31
#print axioms literalConeConnectingClass_exact31
end HigherReconstruction.PointRecovery.Morita.Z2
end
