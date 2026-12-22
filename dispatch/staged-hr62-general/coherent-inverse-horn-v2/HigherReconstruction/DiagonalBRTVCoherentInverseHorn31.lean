import HigherReconstruction.DiagonalBRTVDegreeMinusOneClosedProducts31

/-!
A specified degree-zero arrow and its specified inverse representative
can be made coherently inverse without changing either arrow. Given
its two genuine homotopies A and B, move B by (fA-Bf)g; the resulting
third horn is filled by (fA-Bf)A. This is an exact degree -2 witness
in the same dg table, not the existence of a comparison functor.
-/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table
open DiagonalWeights
universe u v w
variable {k : Type u} [Field k] {O : Type w} {L : Table.{u,v,w} k O} {X Y : O}
variable (f : L.ZMap X Y 0) (g : L.ZMap Y X 0)
variable (A : (L.hom X X).X (-1)) (B : (L.hom Y Y).X (-1))
variable (hA : (L.hom X X).d (-1) A = L.m (zero_add (0:ℤ)) g.val f.val - L.id X)
variable (hB : (L.hom Y Y).d (-1) B = L.m (zero_add (0:ℤ)) f.val g.val - L.id Y)

def inverseHornObstruction31 : (L.hom X Y).X (-1) :=
  L.m (zero_add (-1:ℤ)) f.val A - L.m (add_zero (-1:ℤ)) B f.val

include hA hB in
theorem inverseHornObstruction_closed31 :
    (L.hom X Y).d (-1) (inverseHornObstruction31 f A B) = 0 := by
  have ha : L.m (zero_add (0:ℤ)) f.val (L.m (zero_add (0:ℤ)) g.val f.val) =
      L.m (zero_add (0:ℤ)) (L.m (zero_add (0:ℤ)) f.val g.val) f.val :=
    (L.assoc (zero_add (0:ℤ)) (zero_add (0:ℤ)) f.val g.val f.val).symm
  rw [inverseHornObstruction31,map_sub,d_zero_left_minusOne31,d_zero_right_minusOne31,hA,hB,
    map_sub,map_sub,LinearMap.sub_apply,(L.unit f.val).2,(L.unit f.val).1,ha,sub_self]

def inverseHornAdjusted31 : (L.hom Y Y).X (-1) :=
  B + L.m (add_zero (-1:ℤ)) (inverseHornObstruction31 f A B) g.val

include hA hB in
theorem inverseHornAdjusted_d31 :
    (L.hom Y Y).d (-1) (inverseHornAdjusted31 f g A B) =
      L.m (zero_add (0:ℤ)) f.val g.val - L.id Y := by
  rw [inverseHornAdjusted31,map_add,d_zero_right_minusOne31,
    inverseHornObstruction_closed31 f g A B hA hB,map_zero,LinearMap.zero_apply,add_zero]
  exact hB

def inverseHornFill31 : (L.hom X Y).X (-2) :=
  L.m (show (-1:ℤ)+(-1)=(-2) by decide) (inverseHornObstruction31 f A B) A

include hA hB in
theorem inverseHornFill_d31 :
    (L.hom X Y).d (-2) (inverseHornFill31 f A B) =
      L.m (zero_add (-1:ℤ)) f.val A -
        L.m (add_zero (-1:ℤ)) (inverseHornAdjusted31 f g A B) f.val := by
  let o := inverseHornObstruction31 f A B
  have ho : (L.hom X Y).d (-1) o = 0 := inverseHornObstruction_closed31 f g A B hA hB
  have hp : (L.hom X Y).d (-2) (inverseHornFill31 f A B) =
      -L.m (add_zero (-1:ℤ)) o ((L.hom X X).d (-1) A) := by
    change (L.hom X Y).d (-2) (L.m (show (-1:ℤ)+(-1)=(-2) by decide) o A) = _
    rw [L.leibniz,ho,map_zero,LinearMap.zero_apply,zero_add,
      twist,if_neg (show (-1:ℤ) % 2 ≠ 0 by decide)]
    rfl
  have hh : L.m (add_zero (-1:ℤ)) o (L.m (zero_add (0:ℤ)) g.val f.val) =
      L.m (add_zero (-1:ℤ)) (L.m (add_zero (-1:ℤ)) o g.val) f.val :=
    (L.assoc (add_zero (-1:ℤ)) (add_zero (-1:ℤ)) o g.val f.val).symm
  rw [hp,hA,map_sub,(L.unit o).2,hh]
  change _ = L.m (zero_add (-1:ℤ)) f.val A -
    L.m (add_zero (-1:ℤ)) (B + L.m (add_zero (-1:ℤ)) o g.val) f.val
  rw [map_add,LinearMap.add_apply]
  dsimp only [o,inverseHornObstruction31]
  abel

#print axioms inverseHornObstruction_closed31
#print axioms inverseHornAdjusted_d31
#print axioms inverseHornFill_d31
end HigherReconstruction.PointRecovery.Morita.Table
end
