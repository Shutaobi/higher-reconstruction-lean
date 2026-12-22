import HigherReconstruction.DiagonalMoritaCompose

/-! Degree -1 dg product identities with a closed degree zero factor,
in the exact table and at the unaltered labelled objects. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table
open DiagonalWeights
universe u v w
variable {k : Type u} [Field k] {O : Type w} {L : Table.{u,v,w} k O}
variable {X Y Z : O}

theorem d_zero_left_minusOne31 (g : L.ZMap Y Z 0) (a : (L.hom X Y).X (-1)) :
    (L.hom X Z).d (-1) (L.m (zero_add (-1:ℤ)) g.val a) =
      L.m (zero_add (0:ℤ)) g.val ((L.hom X Y).d (-1) a) := by
  rw [L.leibniz, show (L.hom Y Z).d 0 g.val = 0 from g.property,
    map_zero,LinearMap.zero_apply,twist,if_pos (show (0:ℤ) % 2 = 0 by decide),zero_add]
  rfl

theorem d_zero_right_minusOne31 (a : (L.hom Y Z).X (-1)) (f : L.ZMap X Y 0) :
    (L.hom X Z).d (-1) (L.m (add_zero (-1:ℤ)) a f.val) =
      L.m (zero_add (0:ℤ)) ((L.hom Y Z).d (-1) a) f.val := by
  rw [L.leibniz, show (L.hom X Y).d 0 f.val = 0 from f.property, map_zero,
    twist, if_neg (show (-1:ℤ) % 2 ≠ 0 by decide),neg_zero,add_zero]
  rfl

#print axioms d_zero_left_minusOne31
#print axioms d_zero_right_minusOne31
end HigherReconstruction.PointRecovery.Morita.Table
end
