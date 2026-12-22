import HigherReconstruction.DiagonalBRTVNativeTestDualIdentity21

/-! The actual two coordinates of the chosen identity lift, with
connecting class read via the literal second-coordinate projection. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open PointRecovery.Morita DiagonalTriangle
open DiagonalClasses (cls)
universe u v w
variable {k : Type u} [Field k] {S : Type w}
variable {L : Table.{u,v,w} k S} {X Y Z : S} (t : L.Test X Y Z)

theorem nativeTestDualId_fst_d21 (w : NativeTestIdConeLift31 t) :
    (L.hom Z Y).d 0 w.x.val.1 = -(L.m (zero_add (0+1:ℤ)) t.f.val w.x.val.2) := by
  have h : (L.hom Z Y).d 0 w.x.val.1 + L.m (zero_add (0+1:ℤ)) t.f.val w.x.val.2 = 0 :=
    congrArg Prod.fst w.x.property
  calc
    _ = ((L.hom Z Y).d 0 w.x.val.1 + L.m (zero_add (0+1:ℤ)) t.f.val w.x.val.2) -
        L.m (zero_add (0+1:ℤ)) t.f.val w.x.val.2 := by abel
    _ = _ := by rw [h,zero_sub]

def nativeTestDualConnectionCycle21 (w : NativeTestIdConeLift31 t) : L.ZMap Z X (0+1) :=
  actualNativeConeSecondCycle31 (Table.post Z t.f) w.x

theorem nativeTestDualConnection_read21 (w : NativeTestIdConeLift31 t) (ht : t.represents) :
    actualNativeTestConnectingClass31 t ht =
      cls (L.hom Z X) (0+1) (nativeTestDualConnectionCycle21 t w) :=
  actualNativeTestConnectingClass_anyLift31 t ht w

theorem nativeTestDualId_coords21 (w : NativeTestIdConeLift31 t) :
    L.m (zero_add (0:ℤ)) t.i.val w.x.val.1 +
      L.m (show (-1:ℤ)+(0+1) = 0 by decide) t.h w.x.val.2 =
      L.id Z + (show (L.hom Z Z).X 0 from (L.hom Z Z).d (-1) (-w.b)) :=
  nativeTestDualId_check21 t w

#print axioms nativeTestDualId_fst_d21
#print axioms nativeTestDualConnection_read21
#print axioms nativeTestDualId_coords21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
