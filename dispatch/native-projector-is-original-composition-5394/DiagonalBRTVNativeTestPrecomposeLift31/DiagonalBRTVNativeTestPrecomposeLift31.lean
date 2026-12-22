import HigherReconstruction.DiagonalBRTVNativeTestConnectingClass31
import HigherReconstruction.DiagonalBRTVNativeTestConePrecompose31
import HigherReconstruction.DiagonalBRTVNativeClosedRightDTransport31

/-! The chosen cone lift of the actual identity extends to a cone
lift of an arbitrary original closed incoming arrow. The preceding
boundary is its actual right composite with the same arrow. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open PointRecovery.Morita DiagonalTriangle
open DiagonalClasses (cycles cls onH)
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,v,w} k S}
  {X Y Z W : S} (c : L.Test X Y Z)
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

def actualNativeTestLeftIdCycle31 {q : ℤ} (z : L.ZMap W Z q) : L.ZMap W Z (0+q) :=
  L.zcomp rfl ⟨L.id Z,L.closed Z⟩ z

theorem actualNativeTestPrecomposeLift_read31 {q : ℤ}
    (x : NativeTestIdConeLift31 c) (z : L.ZMap W Z q) :
    onH (c.check W) (0+q) (cls (mappingCone (Table.post W c.f)) (0+q)
      (actualNativeTestConePrecomposeCycle31 c x.x z)) =
      cls (L.hom W Z) (0+q) (actualNativeTestLeftIdCycle31 z) := by
  have e : (-1 : ℤ)+1=0 := by decide
  have eq : (-1 : ℤ)+q+1=0+q := by omega
  let w : (L.hom W Z).X ((-1 : ℤ)+q) := L.m rfl x.b z.val
  have he : (c.check W).app (0+q) (actualNativeTestConePrecomposeCycle31 c x.x z).val =
      L.m rfl ((c.check Z).app 0 x.x.val) z.val :=
    actualNativeTestConePrecompose_ev31 c x.x z
  have hd : L.m (show (0:ℤ)+q=0+q from rfl)
        (cast (congrArg (L.hom Z Z).X e) ((L.hom Z Z).d (-1) x.b)) z.val =
      cast (congrArg (L.hom W Z).X eq) ((L.hom W Z).d ((-1 : ℤ)+q) w) :=
    actualNativeClosedRightDTransport31 e rfl eq x.b z
  have hr : L.m rfl ((c.check Z).app 0 x.x.val) z.val +
      L.m rfl (cast (congrArg (L.hom Z Z).X e) ((L.hom Z Z).d (-1) x.b)) z.val =
      (actualNativeTestLeftIdCycle31 z).val := by
    have h := congrArg (fun a : (L.hom Z Z).X 0 => L.m (show (0:ℤ)+q=0+q from rfl) a z.val) x.eq
    rw [map_add,LinearMap.add_apply] at h
    exact h
  rw [← he,hd] at hr
  exact actualNativeQuasiLift_classReadAt31 (c.check W) eq
    (actualNativeTestConePrecomposeCycle31 c x.x z) (actualNativeTestLeftIdCycle31 z) w hr

#print axioms actualNativeTestLeftIdCycle31
#print axioms actualNativeTestPrecomposeLift_read31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
