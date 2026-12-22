import HigherReconstruction.DiagonalBRTVNativeTestConnectingClass31
import HigherReconstruction.DiagonalBRTVNativeTestConePrecompose31
import HigherReconstruction.DiagonalBRTVNativeTestConeGenerators31

/-! Two genuine Test representatives with the same f are compared
on the literal single cone of f. Parameterizing by f removes only
unnecessary transports of this identical cone, not any structure. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open PointRecovery.Morita DiagonalTriangle
open DiagonalClasses (H cycles cls onCycles onH onH_cls onH_bij)
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,v,w} k S}
    {X Y Z V W : S}
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

structure NativeTestOnArrow31 (f : L.ZMap X Y 0) (Z : S) where
  i : L.ZMap Y Z 0
  h : (L.hom X Z).X (-1)
  dh : (L.hom X Z).d (-1) h=L.m (zero_add 0) i.val f.val

def NativeTestOnArrow31.test {f : L.ZMap X Y 0} (c : NativeTestOnArrow31 f Z) : L.Test X Y Z :=
  ⟨f,c.i,c.h,c.dh⟩

def actualNativeTestOnArrow31 (c : L.Test X Y Z) : NativeTestOnArrow31 c.f Z :=
  ⟨c.i,c.h,c.dh⟩

theorem actualNativeTestIdLift_checkH31 (c : L.Test X Y Z) (x : NativeTestIdConeLift31 c) :
    onH (c.check Z) 0 (cls (mappingCone (Table.post Z c.f)) 0 x.x)=L.ident Z :=
  actualNativeQuasiLift_classReadAt31 (c.check Z) (show (-1:ℤ)+1=0 by decide)
    x.x ⟨L.id Z,L.closed Z⟩ x.b x.eq

theorem actualNativeTest_precompCheckH0_31 (c : L.Test X Y Z)
    (x : cycles (mappingCone (Table.post V c.f)) 0) (b : L.ZMap W V 0) :
    onH (c.check W) 0 (cls (mappingCone (Table.post W c.f)) 0
      (actualNativeTestConePrecomposeCycle31 c x b)) =
      L.comp (zero_add 0) (onH (c.check V) 0 (cls (mappingCone (Table.post V c.f)) 0 x))
        (Table.degreeZero b) := by
  rw [onH_cls,onH_cls,Table.comp_cls]
  exact congrArg (cls (L.hom W Z) 0) (Subtype.ext (actualNativeTestConePrecompose_ev31 c x b))

theorem actualNativeTestOnArrow_precompSame31 {f : L.ZMap X Y 0}
    (c : NativeTestOnArrow31 f Z) (d : NativeTestOnArrow31 f V)
    (x : cycles (mappingCone (Table.post Z f)) 0) (z : L.ZMap W Z 0) :
    actualNativeTestConePrecomposeCycle31 c.test x z = actualNativeTestConePrecomposeCycle31 d.test x z :=
  Subtype.ext rfl

def actualNativeTestOnArrowMap31 {f : L.ZMap X Y 0}
    (c : NativeTestOnArrow31 f Z) (d : NativeTestOnArrow31 f V) (hc : c.test.represents) : L.ZMap Z V 0 :=
  onCycles (d.test.check Z) 0 (actualNativeTest_chooseIdConeLift31 c.test hc).x

theorem actualNativeTestOnArrowMap_cls31 {f : L.ZMap X Y 0}
    (c : NativeTestOnArrow31 f Z) (d : NativeTestOnArrow31 f V) (hc : c.test.represents) :
    Table.degreeZero (actualNativeTestOnArrowMap31 c d hc) =
      onH (d.test.check Z) 0 (cls (mappingCone (Table.post Z f)) 0
        (actualNativeTest_chooseIdConeLift31 c.test hc).x) :=
  (onH_cls _ _).symm

#print axioms actualNativeTestIdLift_checkH31
#print axioms actualNativeTest_precompCheckH0_31
#print axioms actualNativeTestOnArrow_precompSame31
#print axioms actualNativeTestOnArrowMap_cls31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
