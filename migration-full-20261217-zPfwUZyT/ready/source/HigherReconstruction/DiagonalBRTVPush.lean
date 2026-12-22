import HigherReconstruction.DiagonalBRTVTest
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

namespace Test
variable (c : L.Test X Y Z) (F : L.Arrow M)

def push : M.Test X Y Z where
  f := onCycles (F.f X Y) 0 c.f
  i := onCycles (F.f Y Z) 0 c.i
  h := (F.f X Z).app (-1) c.h
  dh := by
    rw [(F.f X Z).comm,c.dh]
    exact F.mul (zero_add 0) c.i.val c.f.val

theorem square (T : S) (n : ℤ) (x : (L.hom T X).X n) :
    (post T (c.push F).f).app n ((F.f T X).app n x) =
      (F.f T Y).app n ((post T c.f).app n x) :=
  (F.mul (zero_add n) c.f.val x).symm

def vertical (T : S) :=
  remap (post T c.f) (post T (c.push F).f) (F.f T X) (F.f T Y) (c.square F T)

theorem commute (T : S) (n : ℤ) (x : (mappingCone (post T c.f)).X n) :
    ((c.push F).check T).app n ((c.vertical F T).app n x) =
      (F.f T Z).app n ((c.check T).app n x) := by
  change _ = (F.f T Z).app n (L.m (zero_add n) c.i.val x.1 +
    L.m (show -1+(n+1)=n by omega) c.h x.2)
  rw [map_add,F.mul,F.mul]
  rfl

theorem push_iff : (c.push F).represents ↔ c.represents := by
  apply forall_congr'
  intro T
  exact (comparison (remap_quasi _ _ _ _ (c.square F T) (F.quasi T X) (F.quasi T Y))
    (F.quasi T Z) (c.commute F T)).symm

#print axioms push
#print axioms push_iff
end Test

end Table
end HigherReconstruction.PointRecovery.Morita
end
