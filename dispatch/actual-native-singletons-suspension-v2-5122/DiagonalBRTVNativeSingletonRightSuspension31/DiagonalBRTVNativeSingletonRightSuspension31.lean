import HigherReconstruction.DiagonalBRTVNativeSingletonRightRep31
import HigherReconstruction.DiagonalRightClosure

/-! Literal signed suspension on the same native representable modules.
These forward and backward maps use the actual closed homogeneous
shift arrows of degree +1 and −1, respectively. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table
open DiagonalRight DiagonalTower DiagonalWeights
universe u v w
variable {k : Type u} [Field k] {S : Type w}
variable {L : Table.{u,v,w} k S} {X Y : S}

def singletonRightSuspendUp31 (f : L.ZMap X Y 1) :
    Natural (singletonRightRep31 L X) (suspend (singletonRightRep31 L Y)) where
  atObj U := {
    app n := L.m (show (1:ℤ)+n=n+1 by omega) f.val
    comm n x := by
      change -(L.hom U Y).d (n+1) (L.m (show (1:ℤ)+n=n+1 by omega) f.val x) =
        L.m (show (1:ℤ)+(n+1)=n+1+1 by omega) f.val ((L.hom U X).d n x)
      rw [L.leibniz,show (L.hom X Y).d 1 f.val = 0 from f.property,
        map_zero,LinearMap.zero_apply,zero_add]
      exact neg_neg _ }
  natural {U V} n q t e j x := by
    let p : (1:ℤ)+n=n+1 := by omega
    let p' : (1:ℤ)+t=t+1 := by omega
    change L.m p' f.val (L.m e x j) = L.m (shifted e) (L.m p f.val x) j
    exact (L.reassoc p (shifted e) e p' f.val x j).symm

def singletonRightSuspendDown31 (g : L.ZMap Y X (-1)) :
    Natural (suspend (singletonRightRep31 L Y)) (singletonRightRep31 L X) where
  atObj U := {
    app n := L.m (show (-1:ℤ)+(n+1)=n by omega) g.val
    comm n x := by
      change (L.hom U X).d n (L.m (show (-1:ℤ)+(n+1)=n by omega) g.val x) =
        L.m (show (-1:ℤ)+(n+1+1)=n+1 by omega) g.val (-(L.hom U Y).d (n+1) x)
      rw [L.leibniz,show (L.hom Y X).d (-1) g.val = 0 from g.property,
        map_zero,LinearMap.zero_apply,zero_add,map_neg]
      rw [twist,if_neg (by decide : ¬(-1:ℤ)%2=0)] }
  natural {U V} n q t e j x := by
    let p : (-1:ℤ)+(n+1)=n := by omega
    let p' : (-1:ℤ)+(t+1)=t := by omega
    change L.m p' g.val (L.m (shifted e) x j) = L.m e (L.m p g.val x) j
    exact (L.reassoc p e (shifted e) p' g.val x j).symm

#print axioms singletonRightSuspendUp31
#print axioms singletonRightSuspendDown31
end HigherReconstruction.PointRecovery.Morita.Table
end
