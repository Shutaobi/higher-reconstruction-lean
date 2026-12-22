import HigherReconstruction.DiagonalBRTVNativeTestDualYPrimitive21
import HigherReconstruction.DiagonalBRTVNativeTestDualIdCoords21

/-! Signed coordinate equations for the same native Y column. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open PointRecovery.Morita DiagonalTriangle
universe u v w
variable {k : Type u} [Field k] {S : Type w}
variable {L : Table.{u,v,w} k S} {X Y Z : S} (t : L.Test X Y Z)

structure NativeTestDualYCoords21 (w : NativeTestIdConeLift31 t) where
  a : (L.hom Y Y).X (-1)
  p : (L.hom Y X).X 0
  da : (L.hom Y Y).d (-1) a =
    L.m (zero_add (0:ℤ)) w.x.val.1 t.i.val - L.id Y - L.m (zero_add (0:ℤ)) t.f.val p
  dp : (L.hom Y X).d 0 p = -(L.m (add_zero (0+1:ℤ)) w.x.val.2 t.i.val)

def nativeTestDualYCoords_ofPrimitive21 (w : NativeTestIdConeLift31 t)
    (a : (nativeTestConeDual21 t Y).X (-1))
    (ha : (nativeTestConeDual21 t Y).d (-1) a = nativeTestDualEndpointY21 t w) :
    NativeTestDualYCoords21 t w where
  a := a.1
  p := a.2
  da := by
    have h := congrArg Prod.fst ha
    change (show (L.hom Y Y).X 0 from (L.hom Y Y).d (-1) a.1) +
      L.m (zero_add (0:ℤ)) t.f.val a.2 =
      L.m (zero_add (0:ℤ)) w.x.val.1 t.i.val - L.id Y at h
    exact eq_sub_iff_add_eq.mpr h
  dp := by
    have h := congrArg Prod.snd ha
    change -(L.hom Y X).d 0 a.2 =
      L.m (add_zero (0+1:ℤ)) w.x.val.2 t.i.val - 0 at h
    rw [sub_zero] at h
    calc
      _ = -(-(L.hom Y X).d 0 a.2) := (neg_neg _).symm
      _ = _ := congrArg Neg.neg h

theorem nativeTestDualYCoords_exists21 (w : NativeTestIdConeLift31 t) (ht : t.represents) :
    Nonempty (NativeTestDualYCoords21 t w) := by
  obtain ⟨a,ha,_⟩ := nativeTestDualEndpointY_primitive21 t w ht
  exact ⟨nativeTestDualYCoords_ofPrimitive21 t w a ha⟩

#print axioms nativeTestDualYCoords_ofPrimitive21
#print axioms nativeTestDualYCoords_exists21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
