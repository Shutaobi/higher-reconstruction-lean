import HigherReconstruction.DiagonalBRTVNativeTestConeGenerators31
import HigherReconstruction.DiagonalBRTVNativeTestConnectingClass31

/-! The residual of the true selected inverse on the two original
cone generators and the correction from that same lift. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open PointRecovery.Morita DiagonalTriangle DiagonalTower DiagonalWeights
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,v,w} k S}
  {X Y Z : S} (c : L.Test X Y Z)
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

def actualNativeTestResidualY31 (x : NativeTestIdConeLift31 c) :
    (mappingCone (Table.post Y c.f)).X 0 :=
  actualNativeTestConeYGen31 c - actualNativeTestConeRightRaw31 c (zero_add 0) x.x.val c.i.val

def actualNativeTestResidualX31 (x : NativeTestIdConeLift31 c) :
    (mappingCone (Table.post X c.f)).X (-1) :=
  actualNativeTestConeXGen31 c - actualNativeTestConeRightRaw31 c (zero_add (-1)) x.x.val c.h

def actualNativeTestResidualAuxY31 (x : NativeTestIdConeLift31 c) : (L.hom Y Z).X (-1) :=
  L.m (add_zero (-1)) x.b c.i.val

def actualNativeTestResidualAuxX31 (x : NativeTestIdConeLift31 c) : (L.hom X Z).X (-2) :=
  L.m (show (-1:ℤ)+(-1)=-2 by decide) x.b c.h

theorem actualNativeTestIdConeLift_evSub31 (x : NativeTestIdConeLift31 c) :
    L.id Z-(c.check Z).app 0 x.x.val =
      cast (congrArg (L.hom Z Z).X (show (-1:ℤ)+1=0 by decide)) ((L.hom Z Z).d (-1) x.b) := by
  let db₀ : (L.hom Z Z).X 0 :=
    cast (congrArg (L.hom Z Z).X (show (-1:ℤ)+1=0 by decide)) ((L.hom Z Z).d (-1) x.b)
  have h : (c.check Z).app 0 x.x.val + db₀ = L.id Z := x.eq
  rw [← h]
  abel

#print axioms actualNativeTestIdConeLift_evSub31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
