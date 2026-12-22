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

def rightClosedChain31 (j : L.ZMap U V 0) : Chain (L.hom V W) (L.hom U W) where
  app n :=
    { toFun := fun x => L.m (add_zero n) x j.val
      map_add' := by intro x y; rw [map_add,LinearMap.add_apply]
      map_smul' := by intro a x; rw [map_smul,LinearMap.smul_apply] }
  comm n x := by
    change (L.hom U W).d n (L.m (add_zero n) x j.val) = L.m (add_zero (n+1)) ((L.hom V W).d n x) j.val
    have hz : DiagonalWeights.twist n (0 : (L.hom U W).X (n+1)) = 0 := by
      unfold DiagonalWeights.twist
      split <;> simp
    rw [L.leibniz,show (L.hom U V).d 0 j.val = 0 from j.property,map_zero,hz,add_zero]

def conePostRightClosedChain31 (f : L.ZMap X Y 0) (j : L.ZMap U V 0) :
    Chain (mappingCone (L.post V f)) (mappingCone (L.post U f)) where
  app n := (((rightClosedChain31 (W:=Y) j).app n).comp (LinearMap.fst _ _ _)).prod
    (((rightClosedChain31 (W:=X) j).app (n+1)).comp (LinearMap.snd _ _ _))
  comm n x := by
    apply Prod.ext
    · change (L.hom U Y).d n ((rightClosedChain31 (W:=Y) j).app n x.1) +
        L.m (zero_add (n+1)) f.val (L.m (add_zero (n+1)) x.2 j.val) =
        L.m (add_zero (n+1)) ((L.hom V Y).d n x.1 + L.m (zero_add (n+1)) f.val x.2) j.val
      rw [(rightClosedChain31 (W:=Y) j).comm,
        ← L.reassoc (zero_add (n+1)) (add_zero (n+1)) (add_zero (n+1)) (zero_add (n+1)) f.val x.2 j.val,
        map_add,LinearMap.add_apply]
      rfl
    · change -(L.hom U X).d (n+1) ((rightClosedChain31 (W:=X) j).app (n+1) x.2) =
        (rightClosedChain31 (W:=X) j).app (n+1+1) (-(L.hom V X).d (n+1) x.2)
      rw [(rightClosedChain31 (W:=X) j).comm,map_neg]

#print axioms rightClosedChain31
#print axioms conePostRightClosedChain31
end HigherReconstruction.PointRecovery.Morita.Table
end
