import HigherReconstruction.DiagonalBRTVTest
import HigherReconstruction.DiagonalBRTVIso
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

def move (e : c.f.val+(show (L.hom X Y).X 0 from (L.hom X Y).d (-1) a) = f'.val) : L.Test X Y Z where
  f := f'
  i := c.i
  h := c.h + L.m (zero_add (-1)) c.i.val a
  dh := by
    rw [map_add,c.dh,L.leibniz,show (L.hom Y Z).d 0 c.i.val = 0 from c.i.property,
      map_zero,LinearMap.zero_apply,zero_add,← e,map_add]
    rfl

def shearFn (T : S) (n : ℤ) :
    (mappingCone (post T f')).X n →ₗ[k] (mappingCone (post T c.f)).X n :=
  ((LinearMap.fst _ _ _) +
    (L.m (show -1+(n+1)=n by omega) a).comp (LinearMap.snd _ _ _)).prod (LinearMap.snd _ _ _)

def shear (e : c.f.val+(show (L.hom X Y).X 0 from (L.hom X Y).d (-1) a) = f'.val) (T : S) : Chain (mappingCone (post T f')) (mappingCone (post T c.f)) where
  app n := c.shearFn f' a T n
  comm n x := by
    apply Prod.ext
    · change (L.hom T Y).d n (x.1+L.m (show -1+(n+1)=n by omega) a x.2) +
        L.m (zero_add (n+1)) c.f.val x.2 =
        (L.hom T Y).d n x.1 + L.m (zero_add (n+1)) f'.val x.2 +
        L.m (show -1+(n+1+1)=n+1 by omega) a (-(L.hom T X).d (n+1) x.2)
      rw [map_add,L.leibniz,twist,if_neg (by decide),← e,map_add,LinearMap.add_apply,map_neg]
      have perm {D : Type v} [AddCommGroup D] (p q r s : D) :
          p+(q+r)+s = p+(s+q)+r := by abel
      exact perm _ _ _ _
    · rfl

include e in
theorem shear_quasi (T : S) : Quasi (c.shear f' a e T) := by
  apply strictIso
  intro n
  constructor
  · rintro ⟨b,x⟩ ⟨d,y⟩ h
    obtain rfl : x = y := congrArg Prod.snd h
    exact Prod.ext (add_right_cancel (congrArg Prod.fst h)) rfl
  · rintro ⟨b,x⟩
    exact ⟨(b-L.m (show -1+(n+1)=n by omega) a x,x),Prod.ext (sub_add_cancel _ _) rfl⟩

#print axioms move
#print axioms shear_quasi
end Test

end Table
end HigherReconstruction.PointRecovery.Morita
end
