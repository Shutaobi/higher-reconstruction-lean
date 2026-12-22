import HigherReconstruction.DiagonalBRTVNativeTestProjectionNormalized31

/-! The canonical closed forward map from one native Test to a second
Test of the same literal first arrow respects the degree-one connector.
It is read from the very identity lift defining the first connector.
No inverse of this map or geometric distinguished triangle is asserted. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open PointRecovery.Morita DiagonalTriangle
open DiagonalClasses (cycles cls onCycles onH onH_cls)
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,v,w} k S}
variable {X Y Z V : S}
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

private def nativeTestSameFirstConeCycle21 {f g : L.ZMap X Y 0} (e : f = g)
    (x : cycles (mappingCone (Table.post Z f)) 0) :
    cycles (mappingCone (Table.post Z g)) 0 :=
  cast (congrArg (fun a : L.ZMap X Y 0 =>
    cycles (mappingCone (Table.post Z a)) 0) e) x

private theorem nativeTestSameFirstProjection21 {f g : L.ZMap X Y 0} (e : f = g)
    (x : cycles (mappingCone (Table.post Z f)) 0) :
    actualNativeConeProjectionH31 (Table.post Z g) 0
        (cls (mappingCone (Table.post Z g)) 0 (nativeTestSameFirstConeCycle21 e x)) =
      actualNativeConeProjectionH31 (Table.post Z f) 0
        (cls (mappingCone (Table.post Z f)) 0 x) := by
  cases e
  rfl

variable (c : L.Test X Y Z) (d : L.Test X Y V) (e : c.f = d.f)

def actualNativeTestSameFirstForward21 (hc : c.represents) : L.ZMap Z V 0 :=
  onCycles (d.check Z) 0
    (nativeTestSameFirstConeCycle21 e (actualNativeTest_chooseIdConeLift31 c hc).x)

theorem actualNativeTestSameFirstForward_cls21 (hc : c.represents) :
    Table.degreeZero (actualNativeTestSameFirstForward21 c d e hc) =
      onH (d.check Z) 0 (cls (mappingCone (Table.post Z d.f)) 0
        (nativeTestSameFirstConeCycle21 e (actualNativeTest_chooseIdConeLift31 c hc).x)) :=
  (onH_cls _ _).symm

theorem actualNativeTestSameFirstForward_connecting21
    (hc : c.represents) (hd : d.represents) :
    L.comp (add_zero ((0:ℤ)+1)) (actualNativeTestConnectingClass31 d hd)
        (Table.degreeZero (actualNativeTestSameFirstForward21 c d e hc)) =
      actualNativeTestConnectingClass31 c hc := by
  let x := actualNativeTest_chooseIdConeLift31 c hc
  calc
    _ = L.comp (add_zero ((0:ℤ)+1)) (actualNativeTestConnectingClass31 d hd)
          (onH (d.check Z) 0 (cls (mappingCone (Table.post Z d.f)) 0
            (nativeTestSameFirstConeCycle21 e x.x))) :=
      congrArg (fun t : L.Hom Z V 0 =>
        L.comp (add_zero ((0:ℤ)+1)) (actualNativeTestConnectingClass31 d hd) t)
        (actualNativeTestSameFirstForward_cls21 c d e hc)
    _ = actualNativeConeProjectionH31 (Table.post Z d.f) 0
          (cls (mappingCone (Table.post Z d.f)) 0 (nativeTestSameFirstConeCycle21 e x.x)) :=
      (actualNativeTestProjection_matchesCompNormalized31 d hd 0
        (cls (mappingCone (Table.post Z d.f)) 0 (nativeTestSameFirstConeCycle21 e x.x))).symm
    _ = actualNativeConeProjectionH31 (Table.post Z c.f) 0
          (cls (mappingCone (Table.post Z c.f)) 0 x.x) :=
      nativeTestSameFirstProjection21 e x.x
    _ = _ := by
      simpa only [actualNativeConeProjectionH_cls31] using
        (actualNativeTestConnectingClass_anyLift31 c hc x).symm

#print axioms actualNativeTestSameFirstForward21
#print axioms actualNativeTestSameFirstForward_cls21
#print axioms actualNativeTestSameFirstForward_connecting21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
