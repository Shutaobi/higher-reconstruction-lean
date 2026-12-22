import HigherReconstruction.DiagonalBRTVShear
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
variable (c : L.Test X Y Z) (f' : L.ZMap X Y 0)
    (a : (L.hom X Y).X (-1)) (e : c.f.val+(show (L.hom X Y).X 0 from (L.hom X Y).d (-1) a) = f'.val)

include e in
theorem shear_apply (T : S) (n : ℤ) (x : (mappingCone (post T f')).X n) :
    (c.check T).app n ((c.shear f' a e T).app n x) =
      ((c.move f' a e).check T).app n x := by
  change L.m (zero_add n) c.i.val (x.1+L.m (show -1+(n+1)=n by omega) a x.2) +
    L.m (show -1+(n+1)=n by omega) c.h x.2 =
      L.m (zero_add n) c.i.val x.1 +
        L.m (show -1+(n+1)=n by omega) (c.h+L.m (zero_add (-1)) c.i.val a) x.2
  rw [map_add,map_add,LinearMap.add_apply,
    L.reassoc (zero_add (-1)) _ (show -1+(n+1)=n by omega) (zero_add n)]
  abel

include e in
theorem move_iff : (c.move f' a e).represents ↔ c.represents := by
  apply forall_congr'
  intro T
  constructor
  · intro h
    exact cancel_pre (c.shear_quasi f' a e T)
      (h.congr (fun n x => (c.shear_apply f' a e T n x).symm))
  · intro h
    exact (h.comp (c.shear_quasi f' a e T)).congr (c.shear_apply f' a e T)

#print axioms shear_apply
#print axioms move_iff
end Test

end Table
end HigherReconstruction.PointRecovery.Morita
end
