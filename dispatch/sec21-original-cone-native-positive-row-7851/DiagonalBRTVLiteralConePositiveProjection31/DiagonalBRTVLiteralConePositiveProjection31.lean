import HigherReconstruction.DiagonalBRTVLiteralSignedSuspensionPostcompose31
import HigherReconstruction.DiagonalBRTVLiteralConeExplicitIdLift31

/-! The positive original cone projection is the actual native
connecting cycle followed by the genuine signed suspension
identity. Its matrix is the original positive lower row and its
H-zero class is the signed shift of the original connecting class. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2
open DiagonalClasses (cls)
open HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
universe u v
variable {k : Type u} [Field k] {A : Type v} [CommRing A] (φ : k →+* A) {f : A}
variable (Q T : Factor A f) {g : Matrix T.size.idx Q.size.idx A}
  (h : g ∈ Q.size.entries T.size A 0) (hg : T.D*g=g*Q.D)
private abbrev literalConeProjClassTable31 (φ : k →+* A) (f : A) := (literal φ f).dg
local notation "L₀" => literalConeProjClassTable31 φ f
local notation "Q₀" => (ULift.up Q : Label f)
local notation "Q₁" => (ULift.up (Factor.literalSuspendFactor31 Q) : Label f)
local notation "C₀" => (ULift.up (Factor.literalConeFactor31 Q T g h hg) : Label f)
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 150000

def literalConeShiftProj31 : (L₀).ZMap (C₀) (Q₁) 0 :=
  literalPostcomposeSignedSuspension31 φ Q (C₀) (literalConeConnectingCycle31 φ Q T h hg)

theorem literalConeShiftProj_raw31 (i : Q.size.idx) (j : (C₀).down.size.idx) :
    raw φ (literalConeShiftProj31 φ Q T h hg).val i j =
      raw φ ((L₀).id (C₀)) (Sum.inr i) j := by
  let valAt (a : Matrix Q.size.idx (C₀).down.size.idx A) := a i j
  calc
    _ = raw φ (literalConeConnectingCycle31 φ Q T h hg).val i j :=
      congrArg valAt (literalPostcomposeSignedSuspension_raw31 φ Q (C₀)
        (literalConeConnectingCycle31 φ Q T h hg))
    _ = raw φ (literalConeRowRight31 φ Q T h hg (C₀) 0 ((L₀).id (C₀))) i j :=
      congrArg (fun z : ((L₀).hom (C₀) (Q₀)).X (0+1) => raw φ z i j)
        (literalConeConnectingCycle_val31 φ Q T h hg)
    _ = _ := rfl

theorem literalConeShiftProj_connectingClass31 :
    (L₀).comp literalSignedSuspensionPostDegree31
      (cls ((L₀).hom (Q₀) (Q₁)) (-1) (literalSuspendFromIdentityCycle21 φ Q))
      (actualNativeTestConnectingClass31 (literalConeTest31 φ Q T h hg)
        (literalConeTest_represents31 φ Q T h hg)) =
    cls ((L₀).hom (C₀) (Q₁)) 0 (literalConeShiftProj31 φ Q T h hg) := by
  let p (z : (L₀).Hom (C₀) (Q₀) (0+1)) : (L₀).Hom (C₀) (Q₁) 0 :=
    (L₀).comp literalSignedSuspensionPostDegree31
      (cls ((L₀).hom (Q₀) (Q₁)) (-1) (literalSuspendFromIdentityCycle21 φ Q)) z
  exact (congrArg p (literalConeConnectingClass_exact31 φ Q T h hg)).trans
    (literalPostcomposeSignedSuspension_class31 φ Q (C₀) (literalConeConnectingCycle31 φ Q T h hg))

#print axioms literalConeShiftProj31
#print axioms literalConeShiftProj_raw31
#print axioms literalConeShiftProj_connectingClass31
end HigherReconstruction.PointRecovery.Morita.Z2
end
