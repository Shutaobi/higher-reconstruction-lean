import HigherReconstruction.DiagonalBRTVNativeTestConnectingClass31

/-! Read the *chosen* identity lift already used to define the
actual connecting class. No other cone or connecting map is chosen. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open PointRecovery.Morita DiagonalTriangle DiagonalWeights
universe u v w
variable {k : Type u} [Field k] {S : Type w}
variable {L : Table.{u,v,w} k S} {X Y Z A B C : S} (t : L.Test X Y Z)

theorem nativeTestDualId_check21 (w : NativeTestIdConeLift31 t) :
    (t.check Z).app 0 w.x.val = L.id Z + (show (L.hom Z Z).X 0 from (L.hom Z Z).d (-1) (-w.b)) := by
  let b : (L.hom Z Z).X 0 := (L.hom Z Z).d (-1) w.b
  have hw : (t.check Z).app 0 w.x.val + b = L.id Z := w.eq
  have hn : (show (L.hom Z Z).X 0 from (L.hom Z Z).d (-1) (-w.b)) = -b :=
    map_neg ((L.hom Z Z).d (-1)) w.b
  calc
    _ = ((t.check Z).app 0 w.x.val + b) + -b := by rw [add_assoc,add_neg_cancel,add_zero]
    _ = _ := congrArg₂ (fun x y : (L.hom Z Z).X 0 => x+y) hw hn.symm

theorem nativeTestDual_comp_dClosedRight21 {p q n : ℤ}
    (e : p+q=n) (a : (L.hom B C).X p) (g : L.ZMap A B q) :
    (L.hom A C).d n (L.m e a g.val) =
      L.m (show p+1+q=n+1 by omega) ((L.hom B C).d p a) g.val := by
  rw [L.leibniz e a g.val,show (L.hom A B).d q g.val = 0 from g.property,map_zero]
  simp [twist]

#print axioms nativeTestDualId_check21
#print axioms nativeTestDual_comp_dClosedRight21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
