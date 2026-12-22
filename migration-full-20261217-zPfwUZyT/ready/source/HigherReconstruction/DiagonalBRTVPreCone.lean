import HigherReconstruction.DiagonalBRTVPost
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

abbrev ConeAt (f : L.ZMap X Y 0) (Z : S) := mappingCone (post Z f)

/-- Precompose a fixed lifted identity by an arbitrary homogeneous
cycle. Both components of the cone must be shifted together. -/
def pre (f : L.ZMap X Y 0) (w : cycles (ConeAt f Z) 0) (g : L.ZMap T Z n) :
    cycles (ConeAt f T) n := by
  have b : (L.hom Z Y).d 0 w.val.1 + L.m (zero_add (0+1)) f.val w.val.2 = 0 :=
    congrArg Prod.fst w.property
  have a : (L.hom Z X).d (0+1) w.val.2 = 0 := neg_eq_zero.mp (congrArg Prod.snd w.property)
  have dg : (L.hom T Z).d n g.val = 0 := g.property
  refine ⟨(L.m (zero_add n) w.val.1 g.val,
    L.m (show 0+1+n=n+1 by omega) w.val.2 g.val),Prod.ext ?_ ?_⟩
  · change (L.hom T Y).d n (L.m (zero_add n) w.val.1 g.val) +
      L.m (zero_add (n+1)) f.val (L.m (show 0+1+n=n+1 by omega) w.val.2 g.val) = 0
    rw [L.leibniz,dg,map_zero,twist_zero,add_zero,eq_neg_of_add_eq_zero_left b,
      map_neg,LinearMap.neg_apply,L.reassoc (zero_add (0+1))
      (show 0+1+n=n+1 by omega) (show 0+1+n=n+1 by omega) (zero_add (n+1)),neg_add_cancel]
  · change -(L.hom T X).d (n+1) (L.m (show 0+1+n=n+1 by omega) w.val.2 g.val) = 0
    rw [L.leibniz,dg,a,map_zero,LinearMap.zero_apply,map_zero,twist_zero,add_zero,neg_zero]

variable {W : S} (c : L.Test X Y W)

theorem pre_ev (w : cycles (ConeAt c.f Z) 0) (g : L.ZMap T Z n) :
    (c.check T).app n (pre c.f w g).val =
      L.m (zero_add n) ((c.check Z).app 0 w.val) g.val := by
  change L.m (zero_add n) c.i.val (L.m (zero_add n) w.val.1 g.val) +
      L.m (show -1+(n+1)=n by omega) c.h (L.m (show 0+1+n=n+1 by omega) w.val.2 g.val) =
      L.m (zero_add n) (L.m (zero_add 0) c.i.val w.val.1 +
        L.m (show -1+(0+1:ℤ)=0 by decide) c.h w.val.2) g.val
  rw [map_add,LinearMap.add_apply,L.reassoc (zero_add 0) (zero_add n) (zero_add n) (zero_add n),
    L.reassoc (show -1+(0+1:ℤ)=0 by decide) (zero_add n) (show 0+1+n=n+1 by omega)
      (show -1+(n+1)=n by omega)]

theorem preH (w : cycles (ConeAt c.f Z) 0) (g : L.ZMap T Z n) :
    onH (c.check T) n (cls (ConeAt c.f T) n (pre c.f w g)) =
      L.comp (zero_add n) (degreeZero (onCycles (c.check Z) 0 w)) (cls (L.hom T Z) n g) := by
  rw [onH_cls,degreeZero,comp_cls]
  exact congrArg (cls (L.hom T W) n) (Subtype.ext (c.pre_ev w g))

#print axioms pre
#print axioms preH
end Test
end Table
end HigherReconstruction.PointRecovery.Morita
end
