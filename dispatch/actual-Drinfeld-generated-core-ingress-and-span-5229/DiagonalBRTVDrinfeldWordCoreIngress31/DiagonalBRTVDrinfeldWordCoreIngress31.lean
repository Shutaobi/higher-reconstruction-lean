import HigherReconstruction.DiagonalBRTVDrinfeldWordCoreTable31

/-! Strict ingress into the actual core, strict inclusion back into the
ambient dg table, and the same marked generator with its entire equation. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.ExactDrinfeldFreeModel31
open DiagonalTower (Cochain Chain)
open DiagonalWeights (twist)
universe u v w t
variable {k : Type u} [Field k] {X : Type w}
variable {L : Table.{u,v,w} k X} {Acy : X → Prop}
variable (Q : ExactDrinfeldFreeModel31.{u,v,w,t} L Acy)

def wordCoreIngressChain31 (A B : X) : Chain (L.hom A B) (Q.wordCoreHom31 A B) where
  app n := {
    toFun x := ⟨(Q.ingress.map A B).app n x, ActualWordGenerated31.source A B n x⟩
    map_add' x y := Subtype.ext (map_add ((Q.ingress.map A B).app n) x y)
    map_smul' a x := Subtype.ext (map_smul ((Q.ingress.map A B).app n) a x) }
  comm n x := Subtype.ext ((Q.ingress.map A B).comm n x)

def wordCoreIngress31 : StrictConeFunctor31 L Q.wordCoreTable31 (fun A : X => A) where
  map := Q.wordCoreIngressChain31
  unit A := Subtype.ext (Q.ingress.unit A)
  comp e x y := Subtype.ext (Q.ingress.comp e x y)

def wordCoreInclusion31 : StrictConeFunctor31 Q.wordCoreTable31 Q.dg (fun A : X => A) where
  map := Q.wordCoreInclusionChain31
  unit _ := rfl
  comp _ _ _ := rfl

def wordCoreEpsilon31 (A : X) (h : Acy A) : (Q.wordCoreTable31.hom A A).X (-1) :=
  ⟨Q.epsilon A h, ActualWordGenerated31.epsilon A h⟩

theorem wordCoreEpsilon_d31 (A : X) (h : Acy A) :
    (Q.wordCoreTable31.hom A A).d (-1) (Q.wordCoreEpsilon31 A h) = Q.wordCoreTable31.id A :=
  Subtype.ext (Q.d_epsilon A h)

#print axioms wordCoreIngressChain31
#print axioms wordCoreIngress31
#print axioms wordCoreInclusion31
#print axioms wordCoreEpsilon31
#print axioms wordCoreEpsilon_d31
end HigherReconstruction.PointRecovery.Morita.Table.ExactDrinfeldFreeModel31
end
