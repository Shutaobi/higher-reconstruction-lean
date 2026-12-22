import HigherReconstruction.DiagonalBRTVNativeTestResidualData31

/-! Evaluate the two actual residual coordinates with the original
representing check. The auxiliary b has degree -1; its sign yields
ev(R_X)=d(b h)+(b i)f, not a postulated primitive. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open PointRecovery.Morita DiagonalTriangle DiagonalTower DiagonalWeights
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,v,w} k S}
  {X Y Z : S} (c : L.Test X Y Z)
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

theorem actualNativeTestResidualAuxY_d31 (x : NativeTestIdConeLift31 c) :
    (L.hom Y Z).d (-1) (actualNativeTestResidualAuxY31 c x) =
      L.m (zero_add 0) ((L.hom Z Z).d (-1) x.b) c.i.val := by
  unfold actualNativeTestResidualAuxY31
  have hi : (L.hom Y Z).d 0 c.i.val = 0 := c.i.property
  rw [L.leibniz,hi,map_zero] ; simp [twist]

theorem actualNativeTestResidualAuxX_d31 (x : NativeTestIdConeLift31 c) :
    (L.hom X Z).d (-2) (actualNativeTestResidualAuxX31 c x) =
      L.m (zero_add (-1)) ((L.hom Z Z).d (-1) x.b) c.h -
        (Table.pre Z c.f).app (-1) (actualNativeTestResidualAuxY31 c x) := by
  have ha := L.reassoc (add_zero (-1)) (add_zero (-1)) (zero_add 0) (add_zero (-1))
     x.b c.i.val c.f.val
  change (L.hom X Z).d (-2) (L.m (show (-1:ℤ)+(-1)=-2 by decide) x.b c.h) =
    L.m (zero_add (-1)) ((L.hom Z Z).d (-1) x.b) c.h -
      L.m (add_zero (-1)) (L.m (add_zero (-1)) x.b c.i.val) c.f.val
  rw [L.leibniz,c.dh,← ha] ; simp [twist,sub_eq_add_neg]

theorem actualNativeTestResidualY_eval31 (x : NativeTestIdConeLift31 c) :
    (c.check Y).app 0 (actualNativeTestResidualY31 c x) =
      (L.hom Y Z).d (-1) (actualNativeTestResidualAuxY31 c x) := by
  calc
    _ = c.i.val - L.m (zero_add 0) ((c.check Z).app 0 x.x.val) c.i.val := by
      rw [actualNativeTestResidualY31,map_sub,actualNativeTestConeYGen_eval31,
        actualNativeTestConeRightRaw_eval31]
    _ = L.m (zero_add 0) (L.id Z-(c.check Z).app 0 x.x.val) c.i.val := by
      rw [map_sub,LinearMap.sub_apply,(L.unit c.i.val).1]
    _ = _ := by rw [actualNativeTestIdConeLift_evSub31,actualNativeTestResidualAuxY_d31]

theorem actualNativeTestResidualX_eval31 (x : NativeTestIdConeLift31 c) :
    (c.check X).app (-1) (actualNativeTestResidualX31 c x) =
      (L.hom X Z).d (-2) (actualNativeTestResidualAuxX31 c x) +
        (Table.pre Z c.f).app (-1) (actualNativeTestResidualAuxY31 c x) := by
  calc
    _ = c.h - L.m (zero_add (-1)) ((c.check Z).app 0 x.x.val) c.h := by
      rw [actualNativeTestResidualX31,map_sub,actualNativeTestConeXGen_eval31,
        actualNativeTestConeRightRaw_eval31]
    _ = L.m (zero_add (-1)) (L.id Z-(c.check Z).app 0 x.x.val) c.h := by
      rw [map_sub,LinearMap.sub_apply,(L.unit c.h).1]
    _ = _ := by rw [actualNativeTestIdConeLift_evSub31,actualNativeTestResidualAuxX_d31,sub_add_cancel]

#print axioms actualNativeTestResidualAuxY_d31
#print axioms actualNativeTestResidualAuxX_d31
#print axioms actualNativeTestResidualY_eval31
#print axioms actualNativeTestResidualX_eval31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
