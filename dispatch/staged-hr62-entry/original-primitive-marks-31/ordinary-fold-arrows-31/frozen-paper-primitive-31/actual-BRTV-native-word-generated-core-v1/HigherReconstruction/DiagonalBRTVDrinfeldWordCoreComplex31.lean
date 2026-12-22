import HigherReconstruction.DiagonalBRTVDrinfeldWordCoreDifferential31

/-! Word-generated subcomplex and its literal inclusion, in the same
cohomological grading and on the same original labels. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.ExactDrinfeldFreeModel31
open DiagonalTower (Cochain Chain)
open DiagonalWeights (twist)
universe u v w t
variable {k : Type u} [Field k] {X : Type w}
variable {L : Table.{u,v,w} k X} {Acy : X → Prop}
variable (Q : ExactDrinfeldFreeModel31.{u,v,w,t} L Acy)

def wordCoreD31 (A B : X) (n : ℤ) :
    Q.actualWordSubmodule31 A B n →ₗ[k] Q.actualWordSubmodule31 A B (n+1) where
  toFun x := ⟨(Q.dg.hom A B).d n x.val, Q.actualWordGenerated_d31 x.property⟩
  map_add' x y := Subtype.ext (map_add ((Q.dg.hom A B).d n) x.val y.val)
  map_smul' a x := Subtype.ext (map_smul ((Q.dg.hom A B).d n) a x.val)

def wordCoreHom31 (A B : X) : Cochain.{u,v} k where
  X n := Q.actualWordSubmodule31 A B n
  d := Q.wordCoreD31 A B
  dd n x := Subtype.ext ((Q.dg.hom A B).dd n x.val)

def wordCoreInclusionChain31 (A B : X) : Chain (Q.wordCoreHom31 A B) (Q.dg.hom A B) where
  app n := (Q.actualWordSubmodule31 A B n).subtype
  comm _ _ := rfl

theorem wordCoreD_read31 (A B : X) (n : ℤ)
    (x : (Q.wordCoreHom31 A B).X n) :
    ((Q.wordCoreHom31 A B).d n x).val = (Q.dg.hom A B).d n x.val := rfl

#print axioms wordCoreD31
#print axioms wordCoreHom31
#print axioms wordCoreInclusionChain31
#print axioms wordCoreD_read31
end HigherReconstruction.PointRecovery.Morita.Table.ExactDrinfeldFreeModel31
end
