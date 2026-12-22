import HigherReconstruction.DiagonalBRTVNativeKoszulActualFoldPerfectEpsilon31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsFirstDrinfeldFoldLift31

/-! Extend the very same sized first strict Fold through a named
second free Drinfeld quotient at the exact native perfect labels.
The prescribed generators have genuine degree -1 literal images.
This does not assert any free quotient witness or its H⁰ comparison. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian BoundedCoh KoszulBounded31 PointRecovery.Morita
open TableHomLift31 (liftTable componentEquiv liftTable_contraction_iff)
universe u
variable {k I R : Type u} [Field k] [Fintype I] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F)
set_option maxRecDepth 4300

private abbrev nativeSecondPerfectFoldTargetLift31 (F : P k I) :=
  liftTable (Z2.literal (algebraMap k (P k I)) F).dg

abbrev ActualKoszulCohsSecondDrinfeldLiftModel31 (Q₁ : ActualKoszulCohsFirstDrinfeldLiftModel31 F) :=
  Table.ExactDrinfeldFreeModel31.{u,u+1,u+1,u+1} Q₁.dg (nativeKoszulPerfectProjectiveLabel31 s)

def nativeKoszulActualFoldPerfectEpsilonLift31 (a : Affine F)
    (A : actualKoszulFiniteProjectiveObj31 F) (h : nativeKoszulPerfectProjectiveLabel31 s A) :
    ((nativeSecondPerfectFoldTargetLift31 F).hom
      (actualCohsFoldLabel31 A) (actualCohsFoldLabel31 A)).X (-1) :=
  componentEquiv ((Z2.literal (algebraMap k (P k I)) F).dg.hom
    (actualCohsFoldLabel31 A) (actualCohsFoldLabel31 A)) (-1)
    (nativeKoszulActualFoldPerfectEpsilon31 s a A h)

theorem nativeKoszulActualFoldPerfectEpsilonLift_d31 (a : Affine F)
    (A : actualKoszulFiniteProjectiveObj31 F) (h : nativeKoszulPerfectProjectiveLabel31 s A) :
    ((nativeSecondPerfectFoldTargetLift31 F).hom
      (actualCohsFoldLabel31 A) (actualCohsFoldLabel31 A)).d (-1)
        (nativeKoszulActualFoldPerfectEpsilonLift31 s a A h) =
      (nativeSecondPerfectFoldTargetLift31 F).id (actualCohsFoldLabel31 A) :=
  (liftTable_contraction_iff (Z2.literal (algebraMap k (P k I)) F).dg
    (actualCohsFoldLabel31 A) (nativeKoszulActualFoldPerfectEpsilon31 s a A h)).mpr
      (nativeKoszulActualFoldPerfectEpsilon_d31 s a A h)

variable (Q₁ : ActualKoszulCohsFirstDrinfeldLiftModel31 F)
variable (Q₂ : ActualKoszulCohsSecondDrinfeldLiftModel31 s Q₁)

def actualKoszulCohsSecondDrinfeldFoldLiftData31 (a : Affine F) :
    Table.ExactDrinfeldStrictExtension31 Q₂.ingress
      (actualKoszulCohsFirstDrinfeldFoldLift31 Q₁) Q₂.epsilon
        (fun A h => nativeKoszulActualFoldPerfectEpsilonLift31 s a A h) :=
  Q₂.extend (nativeSecondPerfectFoldTargetLift31 F) (actualCohsFoldLabel31 (F:=F))
    (actualKoszulCohsFirstDrinfeldFoldLift31 Q₁)
    (fun A h => nativeKoszulActualFoldPerfectEpsilonLift31 s a A h)
    (fun A h => nativeKoszulActualFoldPerfectEpsilonLift_d31 s a A h)

def actualKoszulCohsSecondDrinfeldFoldLift31 (a : Affine F) :
    Table.StrictConeFunctor31 Q₂.dg (nativeSecondPerfectFoldTargetLift31 F) (actualCohsFoldLabel31 (F:=F)) :=
  (actualKoszulCohsSecondDrinfeldFoldLiftData31 s Q₁ Q₂ a).extension

theorem actualKoszulCohsSecondDrinfeldFoldLift_source31 (a : Affine F)
    (A B : actualKoszulFiniteProjectiveObj31 F) (n : ℤ) (x : (Q₁.dg.hom A B).X n) :
    ((actualKoszulCohsSecondDrinfeldFoldLift31 s Q₁ Q₂ a).map A B).app n ((Q₂.ingress.map A B).app n x) =
      ((actualKoszulCohsFirstDrinfeldFoldLift31 Q₁).map A B).app n x :=
  (actualKoszulCohsSecondDrinfeldFoldLiftData31 s Q₁ Q₂ a).onSource A B n x

theorem actualKoszulCohsSecondDrinfeldFoldLift_epsilon31 (a : Affine F)
    (A : actualKoszulFiniteProjectiveObj31 F) (h : nativeKoszulPerfectProjectiveLabel31 s A) :
    ((actualKoszulCohsSecondDrinfeldFoldLift31 s Q₁ Q₂ a).map A A).app (-1) (Q₂.epsilon A h) =
      nativeKoszulActualFoldPerfectEpsilonLift31 s a A h :=
  (actualKoszulCohsSecondDrinfeldFoldLiftData31 s Q₁ Q₂ a).onEpsilon A h

#print axioms nativeKoszulActualFoldPerfectEpsilonLift_d31
#print axioms actualKoszulCohsSecondDrinfeldFoldLiftData31
#print axioms actualKoszulCohsSecondDrinfeldFoldLift31
#print axioms actualKoszulCohsSecondDrinfeldFoldLift_source31
#print axioms actualKoszulCohsSecondDrinfeldFoldLift_epsilon31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
