import HigherReconstruction.DiagonalBRTVCoherentInverseHorn31

/-! The degree-zero arrows are fixed indices. Only the original two
homotopy slots and the displayed degree -2 slot are packaged here. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table
universe u v w
variable {k : Type u} [Field k] {O : Type w} {L : Table.{u,v,w} k O} {X Y : O}

structure CoherentInverseData31 (f : L.ZMap X Y 0) (g : L.ZMap Y X 0) where
  a : (L.hom X X).X (-1)
  b : (L.hom Y Y).X (-1)
  c : (L.hom X Y).X (-2)
  da : (L.hom X X).d (-1) a = L.m (zero_add (0:ℤ)) g.val f.val - L.id X
  db : (L.hom Y Y).d (-1) b = L.m (zero_add (0:ℤ)) f.val g.val - L.id Y
  dc : (L.hom X Y).d (-2) c =
    L.m (zero_add (-1:ℤ)) f.val a - L.m (add_zero (-1:ℤ)) b f.val

def coherentInverseDataOfTwo31 (f : L.ZMap X Y 0) (g : L.ZMap Y X 0)
    (A : (L.hom X X).X (-1)) (B : (L.hom Y Y).X (-1))
    (hA : (L.hom X X).d (-1) A = L.m (zero_add (0:ℤ)) g.val f.val - L.id X)
    (hB : (L.hom Y Y).d (-1) B = L.m (zero_add (0:ℤ)) f.val g.val - L.id Y) :
    CoherentInverseData31 f g :=
  ⟨A,inverseHornAdjusted31 f g A B,inverseHornFill31 f A B,hA,
    inverseHornAdjusted_d31 f g A B hA hB,inverseHornFill_d31 f g A B hA hB⟩

#print axioms coherentInverseDataOfTwo31
end HigherReconstruction.PointRecovery.Morita.Table
end
