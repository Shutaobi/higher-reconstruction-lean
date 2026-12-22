import HigherReconstruction.DiagonalBRTVNativeConeSecondCohom31
import HigherReconstruction.DiagonalBRTVNativeQuasiLiftAt31

/-! Connecting H¹ class supplied by the actual representable Test.
Lift the actual identity of the third object into the actual cone,
then read its second component. Its class is independent of which
genuine quasi lift was chosen. The comparison to geometric Dist
remains a separate obligation. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open PointRecovery.Morita DiagonalTriangle DiagonalTower
open DiagonalClasses (cycles cls onH onH_bij)
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,v,w} k S} {X Y Z : S}
variable (c : L.Test X Y Z)
set_option maxRecDepth 4700
set_option synthInstance.maxHeartbeats 145000

private abbrev originalNativeTestCone31 := mappingCone (Table.post Z c.f)
local notation "D₀" => originalNativeTestCone31 c

structure NativeTestIdConeLift31 where
  x : cycles (D₀) 0
  b : (L.hom Z Z).X (-1)
  eq : (c.check Z).app 0 x.val +
    cast (congrArg (L.hom Z Z).X (show (-1:ℤ)+1=0 by decide)) ((L.hom Z Z).d (-1) b) = L.id Z

def actualNativeTest_chooseIdConeLift31 (hc : c.represents) : NativeTestIdConeLift31 c := by
  classical
  have h := actualNativeQuasi_liftAt31 (c.check Z) (hc Z)
    (show (-1:ℤ)+1=0 by decide) (L.id Z) (L.closed Z)
  exact Classical.choice (by
    obtain ⟨x,hx,b,hb⟩ := h
    exact ⟨⟨⟨x,hx⟩,b,hb⟩⟩)

def actualNativeTestConnectingClass31 (hc : c.represents) : L.Hom Z X (0+1) :=
  cls (L.hom Z X) (0+1)
    (actualNativeConeSecondCycle31 (Table.post Z c.f) (actualNativeTest_chooseIdConeLift31 c hc).x)

theorem actualNativeTestConnectingClass_anyLift31 (hc : c.represents)
    (y : NativeTestIdConeLift31 c) :
    actualNativeTestConnectingClass31 c hc =
      cls (L.hom Z X) (0+1) (actualNativeConeSecondCycle31 (Table.post Z c.f) y.x) := by
  let x := actualNativeTest_chooseIdConeLift31 c hc
  let identCycle : cycles (L.hom Z Z) 0 := ⟨L.id Z,L.closed Z⟩
  have ex : onH (c.check Z) 0 (cls (D₀) 0 x.x) = cls (L.hom Z Z) 0 identCycle :=
    actualNativeQuasiLift_classReadAt31 (c.check Z) (show (-1:ℤ)+1=0 by decide) x.x identCycle x.b x.eq
  have ey : onH (c.check Z) 0 (cls (D₀) 0 y.x) = cls (L.hom Z Z) 0 identCycle :=
    actualNativeQuasiLift_classReadAt31 (c.check Z) (show (-1:ℤ)+1=0 by decide) y.x identCycle y.b y.eq
  exact actualNativeConeSecondCycle_clsCongr31 (Table.post Z c.f) 0 x.x y.x
    ((onH_bij (c.check Z) (hc Z) 0).injective (ex.trans ey.symm))

#print axioms actualNativeTest_chooseIdConeLift31
#print axioms actualNativeTestConnectingClass31
#print axioms actualNativeTestConnectingClass_anyLift31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
