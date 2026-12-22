import HigherReconstruction.DiagonalBRTVTest
import HigherReconstruction.DiagonalEnhancementHom

/-! Right composition by an actual closed arrow is a chain map
on both terms of the original represented-cone Yoneda complex. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table
open DiagonalTower (Chain)
open DiagonalTriangle (mappingCone)
universe u v w
variable {k : Type u} [Field k] {S : Type w}
variable {L : Table.{u,v,w} k S} {X Y U V W : S}

abbrev rightClosedChain31 (j : L.ZMap U V 0) : Chain (L.hom V W) (L.hom U W) := L.pre W j

def conePostRightClosedChain31 (f : L.ZMap X Y 0) (j : L.ZMap U V 0) :
    Chain (mappingCone (L.post V f)) (mappingCone (L.post U f)) where
  app n := (((rightClosedChain31 (W:=Y) j).app n).comp (LinearMap.fst _ _ _)).prod
    (((rightClosedChain31 (W:=X) j).app (n+1)).comp (LinearMap.snd _ _ _))
  comm n x := by
    apply Prod.ext
    · change (L.hom U Y).d n ((rightClosedChain31 (W:=Y) j).app n x.1) +
        L.m (zero_add (n+1)) f.val (L.m (add_zero (n+1)) x.2 j.val) =
        L.m (add_zero (n+1)) ((L.hom V Y).d n x.1 + L.m (zero_add (n+1)) f.val x.2) j.val
      have h := (rightClosedChain31 (W:=Y) j).comm n x.1
      change (L.hom U Y).d n ((rightClosedChain31 (W:=Y) j).app n x.1) =
        L.m (add_zero (n+1)) ((L.hom V Y).d n x.1) j.val at h
      rw [h,← L.reassoc (zero_add (n+1)) (add_zero (n+1)) (add_zero (n+1)) (zero_add (n+1)) f.val x.2 j.val,
        map_add,LinearMap.add_apply]
    · change -(L.hom U X).d (n+1) ((rightClosedChain31 (W:=X) j).app (n+1) x.2) =
        (rightClosedChain31 (W:=X) j).app (n+1+1) (-(L.hom V X).d (n+1) x.2)
      rw [(rightClosedChain31 (W:=X) j).comm,map_neg]

#print axioms rightClosedChain31
#print axioms conePostRightClosedChain31
end HigherReconstruction.PointRecovery.Morita.Table
end
