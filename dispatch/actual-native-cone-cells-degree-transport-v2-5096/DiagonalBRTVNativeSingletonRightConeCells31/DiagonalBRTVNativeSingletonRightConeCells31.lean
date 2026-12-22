import HigherReconstruction.DiagonalBRTVNativeSingletonRightCone31

/-! The actual two semi-free cells of the literal right cone
on one native closed arrow. Their degree and differential are read
in the existing mapping cone, not in a substitute complex. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table
open DiagonalRight
universe u v w
variable {k : Type u} [Field k] {S : Type w}
variable {L : Table.{u,v,w} k S} {X Y U : S}
variable (f : L.ZMap X Y 0)

def singletonRightConeHead31 : ((singletonRightCone31 f).c Y).X 0 := (L.id Y,0)

def singletonRightConeTail31 : ((singletonRightCone31 f).c X).X (-1) := (0,L.id X)

theorem singletonRightConeHead_d31 :
    ((singletonRightCone31 f).c Y).d 0 (singletonRightConeHead31 f) = 0 := by
  change ((L.hom Y Y).d 0 (L.id Y) +
    L.m (zero_add ((0:ℤ)+1)) f.val (0 : (L.hom Y X).X ((0:ℤ)+1)),
    -(L.hom Y X).d ((0:ℤ)+1) (0 : (L.hom Y X).X ((0:ℤ)+1))) = (0,0)
  simp only [L.closed,map_zero,add_zero,neg_zero]

theorem singletonRightConeTail_d31 :
    ((singletonRightCone31 f).c X).d (-1) (singletonRightConeTail31 f) =
      (singletonRightCone31 f).act (X:=X) (Y:=Y) 0 0 0 (zero_add 0) f.val
        (singletonRightConeHead31 f) := by
  let idX : (L.hom X X).X ((-1:ℤ)+1) := L.id X
  have hf : L.m (zero_add ((-1:ℤ)+1)) f.val idX = (show (L.hom X Y).X ((-1:ℤ)+1) from f.val) :=
    (L.unit f.val).2
  have hi : (L.hom X X).d ((-1:ℤ)+1) idX = 0 := L.closed X
  change ((L.hom X Y).d (-1) 0 + L.m (zero_add ((-1:ℤ)+1)) f.val idX,
    -(L.hom X X).d ((-1:ℤ)+1) idX) =
      (L.m (zero_add (0:ℤ)) (L.id Y) f.val,
        L.m (add_zero ((0:ℤ)+1)) (0 : (L.hom Y X).X ((0:ℤ)+1)) f.val)
  simp only [map_zero,zero_add,hi,neg_zero,hf,(L.unit f.val).1,LinearMap.zero_apply]

theorem singletonRightConeHead_act31 (n : ℤ) (g : (L.hom U Y).X n) :
    (singletonRightCone31 f).act (X:=U) (Y:=Y) 0 n n (zero_add n) g
      (singletonRightConeHead31 f) = (g,0) := by
  change (L.m (zero_add n) (L.id Y) g,
    L.m (show (0:ℤ)+1+n=n+1 by omega) (0 : (L.hom Y X).X 1) g) = (g,0)
  refine Prod.ext (L.unit g).1 ?_
  simp only [map_zero,LinearMap.zero_apply]

theorem singletonRightConeTail_act31 (n : ℤ) (g : (L.hom U X).X (n+1)) :
    (singletonRightCone31 f).act (X:=U) (Y:=X) (-1) (n+1) n (by omega) g
      (singletonRightConeTail31 f) = (0,g) := by
  change (L.m (show (-1:ℤ)+(n+1)=n by omega) (0 : (L.hom X Y).X (-1)) g,
    L.m (zero_add (n+1)) (L.id X) g) = (0,g)
  refine Prod.ext ?_ (L.unit g).1
  simp only [map_zero,LinearMap.zero_apply]

#print axioms singletonRightConeHead_d31
#print axioms singletonRightConeTail_d31
#print axioms singletonRightConeHead_act31
#print axioms singletonRightConeTail_act31
end HigherReconstruction.PointRecovery.Morita.Table
end
