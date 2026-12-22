import HigherReconstruction.DiagonalBRTVNativeTestDualYPrimitive21

/-! Control the line over the same actual shifted-X generator. Its
differential is the Y generator times f; the target primitive is
read using the same Test homotopy h and the controlled Y primitive. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open PointRecovery.Morita DiagonalTriangle DiagonalWeights
universe u v w
variable {k : Type u} [Field k] {S : Type w}
variable {L : Table.{u,v,w} k S} {X Y Z : S} (t : L.Test X Y Z)

def nativeTestDualEndpointX21 (w : NativeTestIdConeLift31 t)
    (a : (nativeTestConeDual21 t Y).X (-1)) : (nativeTestConeDual21 t X).X (-1) :=
  actualNativeTestConeRightRaw31 t (zero_add (-1)) w.x.val t.h -
  actualNativeTestConeXGen31 t - actualNativeTestConeRightRaw31 t (add_zero (-1)) a t.f.val

theorem nativeTestDualEndpointX_cycle21 (w : NativeTestIdConeLift31 t)
    (a : (nativeTestConeDual21 t Y).X (-1))
    (ha : (nativeTestConeDual21 t Y).d (-1) a = nativeTestDualEndpointY21 t w) :
    (nativeTestConeDual21 t X).d (-1) (nativeTestDualEndpointX21 t w a) = 0 := by
  have h : (nativeTestConeDual21 t Z).d 0 w.x.val = 0 := w.x.property
  have hw := actualNativeTestConeRightRaw_d21 t (zero_add (-1)) w.x.val t.h
  rw [h,actualNativeTestConeRightRaw_zeroLeft21,t.dh] at hw
  change _ = 0 + actualNativeTestConeRightRaw31 t (zero_add (0:ℤ)) w.x.val
    (L.m (zero_add (0:ℤ)) t.i.val t.f.val) at hw
  rw [zero_add] at hw
  have hd := actualNativeTestConeRightRaw_d_closedRight21 t (add_zero (-1)) a t.f
  rw [ha,nativeTestDualEndpointY21,actualNativeTestConeRightRaw_subLeft21] at hd
  have hr := actualNativeTestConeRightRaw_assoc31 t (zero_add (0:ℤ)) (zero_add (0:ℤ))
    (zero_add (0:ℤ)) (zero_add (0:ℤ)) w.x.val t.i.val t.f.val
  rw [nativeTestDualEndpointX21,map_sub,map_sub,hw,actualNativeTestConeXGen_d31,hd,hr]
  exact sub_self _

private theorem nativeTestDualEndpointX_cancel21 {M : Type*} [AddCommGroup M]
    (x a b c : M) : (x+a)-x-(b+c)=a-c-b := by abel

theorem nativeTestDualEndpointX_check21 (w : NativeTestIdConeLift31 t)
    (a : (nativeTestConeDual21 t Y).X (-1)) (b : (L.hom Y Z).X (-2))
    (hb : (L.hom Y Z).d (-2) b = (t.check Y).app (-1) a -
      L.m (add_zero (-1)) (-w.b) t.i.val) :
    (t.check X).app (-1) (nativeTestDualEndpointX21 t w a) =
      (L.hom X Z).d (-2)
        (L.m (show (-1:ℤ)+(-1) = -2 by decide) (-w.b) t.h - L.m (add_zero (-2)) b t.f.val) := by
  let u : (L.hom Z Z).X (-1) := -w.b
  have ha : (t.check Y).app (-1) a =
      (show (L.hom Y Z).X (-1) from (L.hom Y Z).d (-2) b) + L.m (add_zero (-1)) u t.i.val := by
    rw [hb]
    exact (sub_add_cancel _ _).symm
  have hh := L.leibniz (show (-1:ℤ)+(-1) = -2 by decide) u t.h
  have hsgn (z : (L.hom X Z).X ((-2:ℤ)+1)) : twist (-1) z = -z := rfl
  rw [t.dh,hsgn] at hh
  have hh' : (L.hom X Z).d (-2) (L.m (show (-1:ℤ)+(-1) = -2 by decide) u t.h) =
      L.m (zero_add (-1)) ((L.hom Z Z).d (-1) u) t.h -
        L.m (add_zero (-1)) u (L.m (zero_add (0:ℤ)) t.i.val t.f.val) :=
    hh.trans (sub_eq_add_neg _ _).symm
  have hf := nativeTestDual_comp_dClosedRight21 (L:=L) (add_zero (-2)) b t.f
  have hr := L.reassoc (add_zero (-1)) (add_zero (-1)) (zero_add (0:ℤ)) (add_zero (-1))
    u t.i.val t.f.val
  rw [nativeTestDualEndpointX21,map_sub,map_sub,actualNativeTestConeRightRaw_eval31,
    actualNativeTestConeRightRaw_eval31,actualNativeTestConeXGen_eval31,
    nativeTestDualId_check21 t w,ha,map_add,LinearMap.add_apply,map_add,LinearMap.add_apply,
    (L.unit t.h).1,map_sub]
  change _ = (L.hom X Z).d (-2) (L.m (show (-1:ℤ)+(-1) = -2 by decide) u t.h) -
    (L.hom X Z).d (-2) (L.m (add_zero (-2)) b t.f.val)
  rw [hh',hf,hr]
  let A : (L.hom X Z).X (-1) :=
    L.m (zero_add (-1)) ((L.hom Z Z).d (-1) u) t.h
  let B : (L.hom X Z).X (-1) :=
    L.m (add_zero (-1)) ((L.hom Y Z).d (-2) b) t.f.val
  let C : (L.hom X Z).X (-1) :=
    L.m (add_zero (-1)) u (L.m (zero_add (0:ℤ)) t.i.val t.f.val)
  change (t.h+A)-t.h-(B+C)=A-C-B
  exact nativeTestDualEndpointX_cancel21 t.h A B C

theorem nativeTestDualEndpointX_primitive21 (w : NativeTestIdConeLift31 t) (ht : t.represents)
    (a : (nativeTestConeDual21 t Y).X (-1)) (b : (L.hom Y Z).X (-2))
    (ha : (nativeTestConeDual21 t Y).d (-1) a = nativeTestDualEndpointY21 t w)
    (hb : (L.hom Y Z).d (-2) b = (t.check Y).app (-1) a -
      L.m (add_zero (-1)) (-w.b) t.i.val) :
    ∃ h : (nativeTestConeDual21 t X).X (-2),
      (nativeTestConeDual21 t X).d (-2) h = nativeTestDualEndpointX21 t w a :=
  actualNativeQuasi_detectAt21 (t.check X) (ht X) (show (-2:ℤ)+1 = -1 by decide)
    (nativeTestDualEndpointX21 t w a) (nativeTestDualEndpointX_cycle21 t w a ha)
    (L.m (show (-1:ℤ)+(-1) = -2 by decide) (-w.b) t.h - L.m (add_zero (-2)) b t.f.val)
    (nativeTestDualEndpointX_check21 t w a b hb).symm

#print axioms nativeTestDualEndpointX_cycle21
#print axioms nativeTestDualEndpointX_check21
#print axioms nativeTestDualEndpointX_primitive21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
