import HigherReconstruction.DiagonalBRTVSquare
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita
open Characteristic.Upper DiagonalRight DiagonalTower DiagonalCurved DiagonalWeights
  FormalDiagonalHessian DiagonalEnriched DiagonalDGA
open DiagonalClasses (cycles cls cls_eq cls_pick pick congr_two exacts onCycles onH onH_bij onH_cls)
universe u v w
variable {k : Type u} [Field k] {S : Type w} {i j n : ℤ}
set_option maxHeartbeats 720000
set_option synthInstance.maxHeartbeats 100000


open DiagonalTriangle
set_option maxRecDepth 3600

namespace Table
variable {L M : Table.{u,v,w} k S} {X Y Z T : S}
open ConeTransport

/-- A degree-zero arrow, a map out of its target, and a chosen null-
homotopy of their composite. The equation uses the dg differential. -/
structure Test (L : Table.{u,v,w} k S) (X Y Z : S) where
  f : L.ZMap X Y 0
  i : L.ZMap Y Z 0
  h : (L.hom X Z).X (-1)
  dh : (L.hom X Z).d (-1) h = L.m (zero_add 0) i.val f.val

namespace Test
variable (c : L.Test X Y Z)

def ev (n : ℤ) (T : S) :
    (mappingCone (post T c.f)).X n →ₗ[k] (L.hom T Z).X n :=
  ((L.m (zero_add n) c.i.val).comp (LinearMap.fst _ _ _)) +
    ((L.m (show -1+(n+1)=n by omega) c.h).comp (LinearMap.snd _ _ _))

theorem d_h (n : ℤ) (y : (L.hom T X).X (n+1)) :
    (L.hom T Z).d n (L.m (show -1+(n+1)=n by omega) c.h y) =
    L.m (zero_add (n+1)) c.i.val (L.m (zero_add (n+1)) c.f.val y) -
      L.m (show -1+(n+1+1)=n+1 by omega) c.h ((L.hom T X).d (n+1) y) := by
  rw [L.leibniz,c.dh,sub_eq_add_neg]
  exact congrArg₂ HAdd.hAdd (L.reassoc (zero_add 0) (zero_add (n+1))
    (zero_add (n+1)) (zero_add (n+1)) c.i.val c.f.val y) rfl

def check (T : S) : Chain (mappingCone (post T c.f)) (L.hom T Z) where
  app n := c.ev n T
  comm n x := by
    change (L.hom T Z).d n (L.m (zero_add n) c.i.val x.1 +
      L.m (show -1+(n+1)=n by omega) c.h x.2) =
      L.m (zero_add (n+1)) c.i.val ((L.hom T Y).d n x.1 + L.m (zero_add (n+1)) c.f.val x.2) +
        L.m (show -1+(n+1+1)=n+1 by omega) c.h (-(L.hom T X).d (n+1) x.2)
    rw [map_add,c.d_h,L.leibniz,show (L.hom Y Z).d 0 c.i.val = 0 from c.i.property,
      map_zero,LinearMap.zero_apply,zero_add,map_add,map_neg,sub_eq_add_neg]
    exact (add_assoc _ _ _).symm

def represents : Prop := ∀ T, Quasi (c.check T)

#print axioms check
end Test

/-- The third representable module is a cone of a map between
the first two, with an explicit dg-module comparison map. -/
def IsCone (L : Table.{u,v,w} k S) (X Y Z : S) : Prop :=
  ∃ c : L.Test X Y Z, c.represents

end Table
end HigherReconstruction.PointRecovery.Morita
end
