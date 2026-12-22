import HigherReconstruction.DiagonalBRTVDrinfeldWordCoreIngress31
import HigherReconstruction.DiagonalBRTVDrinfeldSameWordTargetExtension31

/-! An actual model on the generated dg table. The strictly prescribed
maps out of the original free model restrict along the true inclusion,
not by choosing new images of words. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.ExactDrinfeldFreeModel31
open DiagonalTower (Cochain Chain)
open DiagonalWeights (twist)
universe u v w t
variable {k : Type u} [Field k] {X : Type w}
variable {L : Table.{u,v,w} k X} {Acy : X → Prop}
variable (Q : ExactDrinfeldFreeModel31.{u,v,w,t} L Acy)

def wordCoreModel31 : ExactDrinfeldFreeModel31.{u,v,w,t} L Acy where
  dg := Q.wordCoreTable31
  ingress := Q.wordCoreIngress31
  epsilon := Q.wordCoreEpsilon31
  d_epsilon := Q.wordCoreEpsilon_d31
  extend M F G eps deps :=
    let E := Q.extend M F G eps deps
    { extension := strictDrinfeldTargetComp31 Q.wordCoreInclusion31 E.extension
      onSource A B n x := E.onSource A B n x
      onEpsilon A h := E.onEpsilon A h }

theorem wordCoreExt_read31 {Y : Type t} (M : Table.{u,v,t} k Y) (F : X → Y)
    (G : StrictConeFunctor31 L M F)
    (eps : ∀ A, Acy A → (M.hom (F A) (F A)).X (-1))
    (deps : ∀ A h, (M.hom (F A) (F A)).d (-1) (eps A h) = M.id (F A))
    (A B : X) (n : ℤ) (x : (Q.wordCoreModel31.dg.hom A B).X n) :
    ((Q.wordCoreModel31.extend M F G eps deps).extension.map A B).app n x =
      ((Q.extend M F G eps deps).extension.map A B).app n x.val := rfl

#print axioms wordCoreModel31
#print axioms wordCoreExt_read31
end HigherReconstruction.PointRecovery.Morita.Table.ExactDrinfeldFreeModel31
end
