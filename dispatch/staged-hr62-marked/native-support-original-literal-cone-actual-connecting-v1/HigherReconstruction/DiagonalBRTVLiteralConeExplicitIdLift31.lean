import HigherReconstruction.DiagonalBRTVLiteralConeTestRepresents31
import HigherReconstruction.DiagonalBRTVNativeTestConnectingClass31

/-! The actual native Test of the standard block cone has the
identity lift obtained by splitting the actual identity matrix.
The true Check isomorphism makes these rows a closed Cone cycle. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2
open DiagonalTriangle DiagonalClasses
open HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
universe u v
variable {k : Type u} [Field k] {A : Type v} [CommRing A] (φ : k →+* A) {f : A}
variable (Q T : Factor A f) {g : Matrix T.size.idx Q.size.idx A}
  (h : g ∈ Q.size.entries T.size A 0) (hg : T.D*g=g*Q.D)
local notation "L₀" => (literal φ f).dg
local notation "Q₀" => (ULift.up Q : Label f)
local notation "C₀" => (ULift.up (Factor.literalConeFactor31 Q T g h hg) : Label f)
local notation "t₀" => (literalConeTest31 φ Q T h hg)
local notation "D₀" => (mappingCone (Table.post (C₀) (t₀).f))
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

def literalConeIdReadRows31 : (D₀).X 0 :=
  (literalConeRowLeft31 φ Q T h hg (C₀) 0 ((L₀).id (C₀)),
   literalConeRowRight31 φ Q T h hg (C₀) 0 ((L₀).id (C₀)))

theorem literalConeIdReadRows_check31 :
    ((t₀).check (C₀)).app 0 (literalConeIdReadRows31 φ Q T h hg) = (L₀).id (C₀) := by
  rw [literalConeTest_check_rows31]
  apply Subtype.ext
  ext i j
  cases i <;> rfl

theorem literalConeCheck_injective31 (U : Label f) (n : ℤ) :
    Function.Injective (((t₀).check U).app n) := by
  intro x y e
  exact (literalConeRowJoin_bij31 φ Q T h hg U n).injective
    ((literalConeTest_check_rows31 φ Q T h hg U n x).symm.trans
      (e.trans (literalConeTest_check_rows31 φ Q T h hg U n y)))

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
  change ((t₀).check (C₀)).app 0 (literalConeIdReadRows31 φ Q T h hg) +
    ((L₀).hom (C₀) (C₀)).d (-1) 0=(L₀).id (C₀)
  rw [literalConeIdReadRows_check31,map_zero,add_zero]

def literalConeConnectingCycle31 : (L₀).ZMap (C₀) (Q₀) (0+1) :=
  actualNativeConeSecondCycle31 (Table.post (C₀) (t₀).f) (literalConeActualIdLift31 φ Q T h hg).x

theorem literalConeConnectingCycle_val31 :
    (literalConeConnectingCycle31 φ Q T h hg).val =
      literalConeRowRight31 φ Q T h hg (C₀) 0 ((L₀).id (C₀)) := rfl

theorem literalConeConnectingClass_exact31 :
    actualNativeTestConnectingClass31 (t₀) (literalConeTest_represents31 φ Q T h hg) =
      cls ((L₀).hom (C₀) (Q₀)) (0+1) (literalConeConnectingCycle31 φ Q T h hg) :=
  actualNativeTestConnectingClass_anyLift31 (t₀) (literalConeTest_represents31 φ Q T h hg)
    (literalConeActualIdLift31 φ Q T h hg)

#print axioms literalConeIdReadRows_check31
#print axioms literalConeCheck_injective31
#print axioms literalConeIdReadRows_d31
#print axioms literalConeActualIdLift31
#print axioms literalConeConnectingCycle_val31
#print axioms literalConeConnectingClass_exact31
end HigherReconstruction.PointRecovery.Morita.Z2
end
