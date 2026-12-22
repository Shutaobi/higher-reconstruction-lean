import HigherReconstruction.DiagonalBRTVLiteralConeIdentityRowsCheck31
import HigherReconstruction.DiagonalBRTVNativeTestConnectingClass31

/-! Assemble the actual native identity lift of the same fixed standard
cone using the separately proved original identity row and check.
Its connecting cycle remains the original lower row with positive sign. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2
open DiagonalTriangle DiagonalClasses
open HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
universe u v
variable {k : Type u} [Field k] {A : Type v} [CommRing A] (φ : k →+* A) {f : A}
variable (Q T : Factor A f) {g : Matrix T.size.idx Q.size.idx A}
  (h : g ∈ Q.size.entries T.size A 0) (hg : T.D*g=g*Q.D)
private abbrev literalConeIdLiftTable31 (φ : k →+* A) (f : A) := (literal φ f).dg
local notation "L₀" => literalConeIdLiftTable31 φ f
local notation "Q₀" => (ULift.up Q : Label f)
local notation "C₀" => (ULift.up (Factor.literalConeFactor31 Q T g h hg) : Label f)
local notation "t₀" => literalConeTest31 φ Q T h hg
local notation "D₀" => literalConeIdDomain31 φ Q T h hg
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

theorem literalConeIdReadRows_d31 :
    (D₀).d 0 (literalConeIdReadRows31 φ Q T h hg) = 0 := by
  apply literalConeCheck_injective31 φ Q T h hg (C₀) (0+1)
  calc
    _ = ((L₀).hom (C₀) (C₀)).d 0 (((t₀).check (C₀)).app 0 (literalConeIdReadRows31 φ Q T h hg)) :=
      (((t₀).check (C₀)).comm 0 (literalConeIdReadRows31 φ Q T h hg)).symm
    _ = ((L₀).hom (C₀) (C₀)).d 0 ((L₀).id (C₀)) :=
      congrArg (((L₀).hom (C₀) (C₀)).d 0) (literalConeIdReadRows_check31 φ Q T h hg)
    _ = 0 := (L₀).closed (C₀)
    _ = _ := (map_zero (((t₀).check (C₀)).app (0+1))).symm

def literalConeActualIdLift31 : NativeTestIdConeLift31 (t₀) := by
  refine ⟨⟨literalConeIdReadRows31 φ Q T h hg,literalConeIdReadRows_d31 φ Q T h hg⟩,0,?_⟩
  exact calc
    ((t₀).check (C₀)).app 0 (literalConeIdReadRows31 φ Q T h hg) +
        ((L₀).hom (C₀) (C₀)).d (-1) 0 =
        ((t₀).check (C₀)).app 0 (literalConeIdReadRows31 φ Q T h hg) := by rw [map_zero,add_zero]
    _ = (L₀).id (C₀) := literalConeIdReadRows_check31 φ Q T h hg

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

#print axioms literalConeIdReadRows_d31
#print axioms literalConeActualIdLift31
#print axioms literalConeConnectingCycle_val31
#print axioms literalConeConnectingClass_exact31
end HigherReconstruction.PointRecovery.Morita.Z2
end
