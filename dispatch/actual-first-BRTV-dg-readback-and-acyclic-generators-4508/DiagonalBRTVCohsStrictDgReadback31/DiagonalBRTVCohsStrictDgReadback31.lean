import HigherReconstruction.DiagonalBRTVOriginalTableClosedHZeroReadback31

/-! Strict dg maps here do not assert Hom-quasi-isomorphisms. The
additional distinguished degree −1 identities are precisely the
generator data before invoking a named dg quotient theorem. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table
open DiagonalTower (Chain)
universe u v w a
variable {k : Type u} [Field k] {X : Type w} {Y : Type a}
variable (L : Table.{u,v,w} k X) (M : Table.{u,v,a} k Y)

structure CohsStrictDgReadback31 extends ClosedHZeroReadback31 L M where
  mul {A B C : X} {p q n : ℤ} (h : p + q = n)
      (x : (L.hom B C).X p) (y : (L.hom A B).X q) :
    (chain A C).app n (L.m h x y) = M.m h ((chain B C).app p x) ((chain A B).app q y)

variable {L M}

def CohsStrictDgReadback31.endMorphism31 (D : CohsStrictDgReadback31 L M) (A : X) :
    DiagonalDGA.Morphism (RingHom.id k) (L.atLabel A) (M.atLabel (D.obj A)) where
  f := D.chain A A
  one := D.one A
  mul := D.mul

structure CohsStrictDgAcyclicWitnesses31 (D : CohsStrictDgReadback31 L M) (Acy : X → Prop) where
  epsilon (A : X) (h : Acy A) : (M.hom (D.obj A) (D.obj A)).X (-1)
  d_epsilon (A : X) (h : Acy A) : (M.hom (D.obj A) (D.obj A)).d (-1) (epsilon A h) = M.id (D.obj A)

#print axioms CohsStrictDgReadback31.endMorphism31
#print axioms CohsStrictDgAcyclicWitnesses31
end HigherReconstruction.PointRecovery.Morita.Table
end
