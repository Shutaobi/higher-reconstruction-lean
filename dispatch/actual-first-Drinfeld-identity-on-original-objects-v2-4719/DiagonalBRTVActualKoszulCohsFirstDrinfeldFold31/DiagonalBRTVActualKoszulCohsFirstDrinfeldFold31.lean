import HigherReconstruction.DiagonalBRTVExactDrinfeldFreeModel31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsFoldConeFunctor31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsFoldAcyclicDgGenerators31

/-! Consume the actual chosen free Drinfeld quotient construction for
the precise projective Cohs table and genuinely acyclic full source.
Its strict extension of Fold uses the real degree −1 contractions from
acyclicity and has the exact original all-degree generator readbacks. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian BoundedCoh PointRecovery.Morita
open DiagonalEnriched (Acyclic)
universe u
variable {k I : Type u} [Field k] [Fintype I]

abbrev ActualKoszulCohsFirstDrinfeldModel31 (F : P k I) :=
  Table.ExactDrinfeldFreeModel31.{u,u,u+1,u+1} (actualKoszulFiniteProjectiveCohsTable31 F)
    (fun A => Acyclic A.val.base.cochain)

variable {F : P k I} (Q : ActualKoszulCohsFirstDrinfeldModel31 F)

def actualKoszulCohsFirstDrinfeldFoldData31 :
    Table.ExactDrinfeldStrictExtension31 Q.ingress (actualKoszulCohsFoldConeFunctor31 F) Q.epsilon
      (fun A h => (actualCohsFoldAcyclicDgGenerators31 F).epsilon A h) :=
  Q.extend (Z2.literal (algebraMap k (P k I)) F).dg (actualCohsFoldLabel31 (F:=F))
    (actualKoszulCohsFoldConeFunctor31 F)
    (fun A h => (actualCohsFoldAcyclicDgGenerators31 F).epsilon A h)
    (fun A h => (actualCohsFoldAcyclicDgGenerators31 F).d_epsilon A h)

def actualKoszulCohsFirstDrinfeldFold31 :
    Table.StrictConeFunctor31 Q.dg (Z2.literal (algebraMap k (P k I)) F).dg (actualCohsFoldLabel31 (F:=F)) :=
  (actualKoszulCohsFirstDrinfeldFoldData31 Q).extension

theorem actualKoszulCohsFirstDrinfeldFold_source31 (A B : actualKoszulFiniteProjectiveObj31 F)
    (n : ℤ) (x : ((actualKoszulFiniteProjectiveCohsTable31 F).hom A B).X n) :
    ((actualKoszulCohsFirstDrinfeldFold31 Q).map A B).app n ((Q.ingress.map A B).app n x) =
      (actualCohsFoldLiteralChain31 A B).app n x :=
  (actualKoszulCohsFirstDrinfeldFoldData31 Q).onSource A B n x

theorem actualKoszulCohsFirstDrinfeldFold_epsilon31 (A : actualKoszulFiniteProjectiveObj31 F)
    (h : Acyclic A.val.base.cochain) :
    ((actualKoszulCohsFirstDrinfeldFold31 Q).map A A).app (-1) (Q.epsilon A h) =
      (actualCohsFoldAcyclicDgGenerators31 F).epsilon A h :=
  (actualKoszulCohsFirstDrinfeldFoldData31 Q).onEpsilon A h

#print axioms actualKoszulCohsFirstDrinfeldFoldData31
#print axioms actualKoszulCohsFirstDrinfeldFold31
#print axioms actualKoszulCohsFirstDrinfeldFold_source31
#print axioms actualKoszulCohsFirstDrinfeldFold_epsilon31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
