import HigherReconstruction.DiagonalBRTVNativeTestDualIdentity21
import HigherReconstruction.DiagonalBRTVNativeTestConeRightDiffRead21
import HigherReconstruction.DiagonalBRTVNativeQuasiControlledBoundary21
import HigherReconstruction.DiagonalBRTVNativeTestConeGenerators31

/-! Control the line over the actual target-Y generator of the
represented cone. The chosen identity lift and the original inclusion
i determine the exact discrepancy. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open PointRecovery.Morita DiagonalTriangle
universe u v w
variable {k : Type u} [Field k] {S : Type w}
variable {L : Table.{u,v,w} k S} {X Y Z : S} (t : L.Test X Y Z)

def nativeTestDualEndpointY21 (w : NativeTestIdConeLift31 t) :
    (nativeTestConeDual21 t Y).X 0 :=
  actualNativeTestConeRightRaw31 t (zero_add (0:ℤ)) w.x.val t.i.val - actualNativeTestConeYGen31 t

theorem nativeTestDualEndpointY_cycle21 (w : NativeTestIdConeLift31 t) :
    (nativeTestConeDual21 t Y).d 0 (nativeTestDualEndpointY21 t w) = 0 := by
  have h : (nativeTestConeDual21 t Z).d 0 w.x.val = 0 := w.x.property
  rw [nativeTestDualEndpointY21,map_sub,
    actualNativeTestConeRightRaw_d_closedRight21 t (zero_add (0:ℤ)) w.x.val t.i,
    h,actualNativeTestConeRightRaw_zeroLeft21,actualNativeTestConeYGen_d31,sub_self]

theorem nativeTestDualEndpointY_check21 (w : NativeTestIdConeLift31 t) :
    (t.check Y).app 0 (nativeTestDualEndpointY21 t w) =
      (L.hom Y Z).d (-1) (L.m (add_zero (-1)) (-w.b) t.i.val) := by
  rw [nativeTestDualEndpointY21,map_sub,actualNativeTestConeRightRaw_eval31,
    actualNativeTestConeYGen_eval31,nativeTestDualId_check21 t w,map_add,
    LinearMap.add_apply,(L.unit t.i.val).1,nativeTestDual_comp_dClosedRight21]
  abel

theorem nativeTestDualEndpointY_primitive21 (w : NativeTestIdConeLift31 t) (ht : t.represents) :
    ∃ a : (nativeTestConeDual21 t Y).X (-1),
      (nativeTestConeDual21 t Y).d (-1) a = nativeTestDualEndpointY21 t w ∧
      ∃ b : (L.hom Y Z).X (-2),
        (L.hom Y Z).d (-2) b = (t.check Y).app (-1) a -
          L.m (add_zero (-1)) (-w.b) t.i.val :=
  actualNativeQuasi_controlledBoundary21 (t.check Y) (ht Y)
    (show (-2:ℤ)+1 = -1 by decide) (show (-1:ℤ)+1 = 0 by decide)
    (nativeTestDualEndpointY21 t w) (nativeTestDualEndpointY_cycle21 t w)
    (L.m (add_zero (-1)) (-w.b) t.i.val) (nativeTestDualEndpointY_check21 t w).symm

#print axioms nativeTestDualEndpointY_cycle21
#print axioms nativeTestDualEndpointY_check21
#print axioms nativeTestDualEndpointY_primitive21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
