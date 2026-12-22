import HigherReconstruction.DiagonalBRTVTest
import HigherReconstruction.DiagonalRightCone

/-! # The represented-cone test is an actual comparison of right dg modules

This works on the literal whole table, without replacing it by a
small-universe or one-object model. All arrow naturality is checked. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table

open DiagonalRight DiagonalTower DiagonalTriangle

universe u v w
variable {k : Type u} [Field k] {S : Type w}
  {L : Table.{u,v,w} k S} {X Y Z : S}

set_option maxHeartbeats 650000

def rightSource (L : Table.{u,v,w} k S) : Source.{u,v,w} k where
  Obj := S
  arrows := Table.hom L
  unit := L.id
  mul _ _ f g := L.m rfl f g

def rightRepresentable (L : Table.{u,v,w} k S) (Y : S) : ModuleR (rightSource L) where
  c x := Table.hom L x Y
  act {X Z} _ _ _ e := (L.m (a:=X) (b:=Z) (c:=Y) e).flip
  unital _ _ x := (L.unit x).2
  assoc _ _ _ x g f := L.assoc rfl rfl x g f
  leibniz _ _ x f := L.leibniz rfl x f

def rightPost (f : L.ZMap X Y 0) :
    Natural (rightRepresentable L X) (rightRepresentable L Y) where
  atObj a := Table.post a f
  natural {_a _b} n _q t e g x :=
    (L.reassoc (zero_add n) e e (zero_add t) f.val x g).symm

namespace Test

/-- The pointwise comparison is exactly the stored `check`;
naturality is the associativity of the two genuine matrix products. -/
def rightCone (c : L.Test X Y Z) :
    Natural (coneOf (rightPost c.f)) (rightRepresentable L Z) where
  atObj a := c.check a
  natural {a b} n q t e f x := by
    change
      L.m (zero_add t) c.i.val (L.m e x.1 f) +
        L.m (show -1+(t+1)=t by omega) c.h (L.m (shifted e) x.2 f) =
      L.m e (L.m (zero_add n) c.i.val x.1 +
        L.m (show -1+(n+1)=n by omega) c.h x.2) f
    rw [map_add, LinearMap.add_apply]
    apply congrArg₂ HAdd.hAdd
    · exact (L.reassoc (zero_add n) e e (zero_add t) c.i.val x.1 f).symm
    · exact (L.reassoc (show -1+(n+1)=n by omega) e (shifted e)
        (show -1+(t+1)=t by omega) c.h x.2 f).symm

theorem represents_rightCone_quasi (c : L.Test X Y Z) (h : c.represents) :
    c.rightCone.QuasiIso := fun a => h a

end Test

#print axioms rightRepresentable
#print axioms rightPost
#print axioms Test.rightCone
#print axioms Test.represents_rightCone_quasi
end HigherReconstruction.PointRecovery.Morita.Table
end
