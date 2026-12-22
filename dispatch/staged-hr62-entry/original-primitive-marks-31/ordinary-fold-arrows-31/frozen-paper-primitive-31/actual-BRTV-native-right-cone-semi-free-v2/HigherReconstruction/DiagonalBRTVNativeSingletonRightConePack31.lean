import HigherReconstruction.DiagonalBRTVNativeSingletonRightConeRead31

/-! Extend any pair of homogeneous cell values to the genuine
right-linear graded map on the literal two-cell cone. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table
open DiagonalRight DiagonalNativeSizedRight31
universe u v
variable {k : Type u} [Field k] {S : Type v} {L : Table.{u,v,v} k S}
variable {X Y : S} {f : L.ZMap X Y 0}
variable (N : ModuleR (singletonRightSource31 L))

theorem singletonRightAct_mul31 {T U V : S} {a b c m n t : ℤ}
    (e : a+b=m) (h : m+c=t) (e' : b+c=n) (h' : a+n=t)
    (x : (N.c V).X a) (y : (L.hom U V).X b) (z : (L.hom T U).X c) :
    N.act m c t h z (N.act a b m e y x) = N.act a n t h' (L.m e' y z) x := by
  subst n
  exact act_assoc N e h h' x y z

variable {N}

def singletonRightConePack31 (r : ℤ) (x : (N.c Y).X r) (y : (N.c X).X (r-1)) :
    (maps (singletonRightCone31 f) N).X r :=
  ⟨fun U n t e =>
    ((N.act (X:=U) (Y:=Y) r n t e.down).flip x).comp (LinearMap.fst _ _ _) +
    ((N.act (X:=U) (Y:=X) (r-1) (n+1) t (by have := e.down; omega)).flip y).comp
      (LinearMap.snd _ _ _),by
    intro U V q h s t m ea eb ec ee j p
    change N.act r s m ec (L.m ea p.1 j) x +
        N.act (r-1) (s+1) m (by omega) (L.m (show q+1+h=s+1 by omega) p.2 j) y =
      N.act t h m ee j (N.act r q t eb p.1 x + N.act (r-1) (q+1) t (by omega) p.2 y)
    rw [map_add]
    exact congrArg₂ (·+·) (singletonRightAct_mul31 N eb ee ea ec x p.1 j).symm
      (singletonRightAct_mul31 N (show (r-1)+(q+1)=t by omega) ee
        (show q+1+h=s+1 by omega) (show (r-1)+(s+1)=m by omega) y p.2 j).symm⟩

theorem singletonRightConePack_head31 (r : ℤ) (x : (N.c Y).X r)
    (y : (N.c X).X (r-1)) :
    singletonRightConeReadHead31 (singletonRightConePack31 (f:=f) r x y) = x := by
  change N.act (X:=Y) (Y:=Y) r 0 r (add_zero r) (L.id Y) x +
    N.act (X:=Y) (Y:=X) (r-1) 1 r (by omega) (0 : (L.hom Y X).X 1) y = x
  have h := N.unital Y r x
  change N.act (X:=Y) (Y:=Y) r 0 r (add_zero r) (L.id Y) x = x at h
  rw [h,map_zero,LinearMap.zero_apply,add_zero]

theorem singletonRightConePack_tail31 (r : ℤ) (x : (N.c Y).X r)
    (y : (N.c X).X (r-1)) :
    singletonRightConeReadTail31 (singletonRightConePack31 (f:=f) r x y) = y := by
  change N.act (X:=X) (Y:=Y) r (-1) (r-1) (by omega) (0 : (L.hom X Y).X (-1)) x +
    N.act (X:=X) (Y:=X) (r-1) 0 (r-1) (add_zero _) (L.id X) y = y
  have h := N.unital X (r-1) y
  change N.act (X:=X) (Y:=X) (r-1) 0 (r-1) (add_zero _) (L.id X) y = y at h
  rw [h,map_zero,LinearMap.zero_apply,zero_add]

#print axioms singletonRightAct_mul31
#print axioms singletonRightConePack31
#print axioms singletonRightConePack_head31
#print axioms singletonRightConePack_tail31
end HigherReconstruction.PointRecovery.Morita.Table
end
