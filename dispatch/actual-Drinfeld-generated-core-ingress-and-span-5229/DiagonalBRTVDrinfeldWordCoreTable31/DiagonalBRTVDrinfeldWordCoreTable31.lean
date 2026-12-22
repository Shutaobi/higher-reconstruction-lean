import HigherReconstruction.DiagonalBRTVDrinfeldWordCoreMultiply31

/-! The actual generated subtable: all operations are the restrictions of
the original dg operations to the word-generated graded submodules. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.ExactDrinfeldFreeModel31
open DiagonalTower (Cochain Chain)
open DiagonalWeights (twist)
universe u v w t
variable {k : Type u} [Field k] {X : Type w}
variable {L : Table.{u,v,w} k X} {Acy : X → Prop}
variable (Q : ExactDrinfeldFreeModel31.{u,v,w,t} L Acy)

def wordCoreId31 (A : X) : (Q.wordCoreHom31 A A).X 0 :=
  ⟨Q.dg.id A, Q.actualWordGenerated_id31 A⟩

theorem wordCoreTwist_read31 (p : ℤ) {A B : X} {n : ℤ}
    (x : (Q.wordCoreHom31 A B).X n) : (twist p x).val = twist p x.val := by
  unfold twist
  split <;> rfl

def wordCoreTable31 : Table.{u,v,w} k X where
  hom := Q.wordCoreHom31
  id := Q.wordCoreId31
  m := Q.wordCoreMul31
  closed A := Subtype.ext (Q.dg.closed A)
  unit x := ⟨Subtype.ext (Q.dg.unit x.val).1, Subtype.ext (Q.dg.unit x.val).2⟩
  assoc e h x y z := Subtype.ext (Q.dg.assoc e h x.val y.val z.val)
  leibniz := by
    intro A B C p q n e x y
    apply Subtype.ext
    have htw := Q.wordCoreTwist_read31 p (Q.wordCoreMul31 (show p+(q+1)=n+1 by omega)
      x ((Q.wordCoreHom31 A B).d q y))
    change (Q.dg.hom A C).d n (Q.dg.m e x.val y.val) =
      Q.dg.m (show p+1+q=n+1 by omega) ((Q.dg.hom B C).d p x.val) y.val +
        (twist p (Q.wordCoreMul31 (show p+(q+1)=n+1 by omega)
          x ((Q.wordCoreHom31 A B).d q y))).val
    rw [htw]
    exact Q.dg.leibniz e x.val y.val

#print axioms wordCoreId31
#print axioms wordCoreTwist_read31
#print axioms wordCoreTable31
end HigherReconstruction.PointRecovery.Morita.Table.ExactDrinfeldFreeModel31
end
