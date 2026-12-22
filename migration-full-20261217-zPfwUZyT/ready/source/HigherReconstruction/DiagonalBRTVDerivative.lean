import HigherReconstruction.DiagonalBRTVPush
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

abbrev d₁ (D : Cochain.{u,v} k) (a : D.X (-1)) : D.X 0 := D.d (-1) a
abbrev d₂ (D : Cochain.{u,v} k) (a : D.X (-2)) : D.X (-1) := D.d (-2) a

namespace Test
variable (f : L.ZMap X Y 0) (b : (L.hom Y Z).X (-1)) (l : (L.hom X Z).X (-2))

/-- Changing the map out of the cone by the differential of a row
(b,l) changes the value on a cone cycle by an explicit boundary. -/
theorem row_closed (n : ℤ) (u : (L.hom T Y).X (n+1)) (v : (L.hom T X).X (n+1+1))
    (hu : (L.hom T Y).d (n+1) u + L.m (zero_add (n+1+1)) f.val v = 0)
    (hv : (L.hom T X).d (n+1+1) v = 0) :
    (L.hom T Z).d n (L.m (show -1+(n+1)=n by omega) b u +
      L.m (show -2+(n+1+1)=n by omega) l v) =
      L.m (zero_add (n+1)) (d₁ (L.hom Y Z) b) u +
        L.m (show -1+(n+1+1)=n+1 by omega)
          (L.m (add_zero (-1)) b f.val + d₂ (L.hom X Z) l) v := by
  rw [map_add,L.leibniz,L.leibniz,eq_neg_of_add_eq_zero_left hu,hv,
    map_zero,twist_zero,add_zero,map_neg,twist,if_neg (by decide),neg_neg,
    map_add,LinearMap.add_apply,L.reassoc (add_zero (-1)) _
      (zero_add (n+1+1)) (show -1+(n+1+1)=n+1 by omega)]
  exact add_assoc _ _ _

#print axioms row_closed
end Test

end Table
end HigherReconstruction.PointRecovery.Morita
end
