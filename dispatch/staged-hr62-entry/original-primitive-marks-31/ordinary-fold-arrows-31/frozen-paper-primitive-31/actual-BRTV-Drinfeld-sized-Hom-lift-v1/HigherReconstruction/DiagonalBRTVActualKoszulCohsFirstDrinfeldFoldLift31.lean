import HigherReconstruction.DiagonalBRTVTableHomLiftStrictCone31
import HigherReconstruction.DiagonalBRTVExactDrinfeldFreeModel31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsFoldConeFunctor31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsFoldAcyclicDgGenerators31

/-! Actual Fold on the degreewise Hom lift, sized for the finite-support
tensor words indexed by the original large projective Cohs labels in
Drinfeld §3.1. The target is the same literal finite factorization
category with lifted complexes, not another category chosen up to H⁰. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian BoundedCoh PointRecovery.Morita
open DiagonalEnriched (Acyclic)
open TableHomLift31 (liftTable componentEquiv strictConeHomLift31 liftTable_contraction_iff)
universe u
variable {k I : Type u} [Field k] [Fintype I]

abbrev ActualKoszulCohsFirstDrinfeldLiftModel31 (F : P k I) :=
  Table.ExactDrinfeldFreeModel31.{u,u+1,u+1,u+1} (liftTable (actualKoszulFiniteProjectiveCohsTable31 F))
    (fun A => Acyclic A.val.base.cochain)

variable {F : P k I}

private abbrev foldTargetLift31 (F : P k I) := liftTable (Z2.literal (algebraMap k (P k I)) F).dg

def actualCohsFoldAcyclicEpsilonLift31 (A : actualKoszulFiniteProjectiveObj31 F)
    (h : Acyclic A.val.base.cochain) :
    ((foldTargetLift31 F).hom (actualCohsFoldLabel31 A) (actualCohsFoldLabel31 A)).X (-1) :=
  componentEquiv ((Z2.literal (algebraMap k (P k I)) F).dg.hom
      (actualCohsFoldLabel31 A) (actualCohsFoldLabel31 A)) (-1)
    ((actualCohsFoldAcyclicDgGenerators31 F).epsilon A h)

theorem actualCohsFoldAcyclicEpsilonLift_d31 (A : actualKoszulFiniteProjectiveObj31 F)
    (h : Acyclic A.val.base.cochain) :
    ((foldTargetLift31 F).hom (actualCohsFoldLabel31 A) (actualCohsFoldLabel31 A)).d (-1)
      (actualCohsFoldAcyclicEpsilonLift31 A h) =
        (foldTargetLift31 F).id (actualCohsFoldLabel31 A) :=
  (liftTable_contraction_iff (Z2.literal (algebraMap k (P k I)) F).dg
    (actualCohsFoldLabel31 A) ((actualCohsFoldAcyclicDgGenerators31 F).epsilon A h)).mpr
    ((actualCohsFoldAcyclicDgGenerators31 F).d_epsilon A h)

variable (Q : ActualKoszulCohsFirstDrinfeldLiftModel31 F)

def actualKoszulCohsFirstDrinfeldFoldLiftData31 :
    Table.ExactDrinfeldStrictExtension31 Q.ingress
      (strictConeHomLift31 (actualKoszulCohsFoldConeFunctor31 F)) Q.epsilon
        (fun A h => actualCohsFoldAcyclicEpsilonLift31 A h) :=
  Q.extend (foldTargetLift31 F) (actualCohsFoldLabel31 (F:=F))
    (strictConeHomLift31 (actualKoszulCohsFoldConeFunctor31 F))
    (fun A h => actualCohsFoldAcyclicEpsilonLift31 A h)
    (fun A h => actualCohsFoldAcyclicEpsilonLift_d31 A h)

def actualKoszulCohsFirstDrinfeldFoldLift31 :
    Table.StrictConeFunctor31 Q.dg (foldTargetLift31 F) (actualCohsFoldLabel31 (F:=F)) :=
  (actualKoszulCohsFirstDrinfeldFoldLiftData31 Q).extension

theorem actualKoszulCohsFirstDrinfeldFoldLift_source31 (A B : actualKoszulFiniteProjectiveObj31 F)
    (n : ℤ) (x : ((liftTable (actualKoszulFiniteProjectiveCohsTable31 F)).hom A B).X n) :
    ((actualKoszulCohsFirstDrinfeldFoldLift31 Q).map A B).app n ((Q.ingress.map A B).app n x) =
      ((strictConeHomLift31 (actualKoszulCohsFoldConeFunctor31 F)).map A B).app n x :=
  (actualKoszulCohsFirstDrinfeldFoldLiftData31 Q).onSource A B n x

theorem actualKoszulCohsFirstDrinfeldFoldLift_epsilon31 (A : actualKoszulFiniteProjectiveObj31 F)
    (h : Acyclic A.val.base.cochain) :
    ((actualKoszulCohsFirstDrinfeldFoldLift31 Q).map A A).app (-1) (Q.epsilon A h) =
      actualCohsFoldAcyclicEpsilonLift31 A h :=
  (actualKoszulCohsFirstDrinfeldFoldLiftData31 Q).onEpsilon A h

#print axioms actualCohsFoldAcyclicEpsilonLift_d31
#print axioms actualKoszulCohsFirstDrinfeldFoldLiftData31
#print axioms actualKoszulCohsFirstDrinfeldFoldLift31
#print axioms actualKoszulCohsFirstDrinfeldFoldLift_source31
#print axioms actualKoszulCohsFirstDrinfeldFoldLift_epsilon31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
