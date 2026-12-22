import HigherReconstruction.DiagonalBRTVNativeTestDualYCoords21
import HigherReconstruction.DiagonalBRTVNativeTestDualXPrimitive21

/-! The original shifted-X coordinate uses exactly the preceding Y
primitive. In particular the relation contains the same p and the
same chosen connecting cycle s. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open PointRecovery.Morita DiagonalTriangle
universe u v w
variable {k : Type u} [Field k] {S : Type w}
variable {L : Table.{u,v,w} k S} {X Y Z : S} (t : L.Test X Y Z)

structure NativeTestDualXCoords21 (w : NativeTestIdConeLift31 t)
    extends NativeTestDualYCoords21 t w where
  q : (L.hom X X).X (-1)
  dq : (L.hom X X).d (-1) q = L.id X + L.m (zero_add (0:ℤ)) p t.f.val -
    L.m (show (0+1:ℤ)+(-1)=0 by decide) w.x.val.2 t.h

theorem nativeTestDualXCoords_exists21 (w : NativeTestIdConeLift31 t) (ht : t.represents) :
    Nonempty (NativeTestDualXCoords21 t w) := by
  obtain ⟨a,ha,b,hb⟩ := nativeTestDualEndpointY_primitive21 t w ht
  obtain ⟨h,hh⟩ := nativeTestDualEndpointX_primitive21 t w ht a b ha hb
  refine ⟨⟨nativeTestDualYCoords_ofPrimitive21 t w a ha,h.2,?_⟩⟩
  have he := congrArg Prod.snd hh
  change -(L.hom X X).d (-1) h.2 =
    L.m (show (0+1:ℤ)+(-1)=0 by decide) w.x.val.2 t.h - L.id X -
      L.m (zero_add (0:ℤ)) a.2 t.f.val at he
  change (L.hom X X).d (-1) h.2 = L.id X + L.m (zero_add (0:ℤ)) a.2 t.f.val -
    L.m (show (0+1:ℤ)+(-1)=0 by decide) w.x.val.2 t.h
  calc
    _ = -(-(L.hom X X).d (-1) h.2) := (neg_neg _).symm
    _ = _ := by rw [he]; abel

#print axioms nativeTestDualXCoords_exists21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
