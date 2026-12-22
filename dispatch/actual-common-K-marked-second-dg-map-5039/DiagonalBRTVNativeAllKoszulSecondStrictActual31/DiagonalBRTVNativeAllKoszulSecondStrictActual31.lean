import HigherReconstruction.DiagonalBRTVNativeAllKoszulSecondStrict31
import HigherReconstruction.DiagonalBRTVNativeAllKoszulAcyclicMarker31

/-! The exact second-quotient strict extension into the named
all-bounded K quotient needs no supplied acyclic-label claim. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian BoundedCoh KoszulBounded31 PointRecovery.Morita
open TableHomLift31 (liftTable)
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F) (Q : NativeAllKoszulPerfectFree31 s)
variable (Q₁ : ActualKoszulCohsFirstDrinfeldLiftModel31 F)
variable (Q₂ : ActualKoszulCohsSecondDrinfeldLiftModel31 s Q₁)
set_option maxRecDepth 4700

def nativeAllKoszulSecondStrictActual31 :
    Table.StrictConeFunctor31 Q₂.dg Q.dg (fun A => A.val) :=
  nativeAllKoszulSecondStrict31 s Q Q₁ Q₂
    (fun A h => nativeAllKoszulPerfectLabel_of_acyclic31 s A.val h)

theorem nativeAllKoszulSecondStrictActual_raw31
    (A B : actualKoszulFiniteProjectiveObj31 F) (n : ℤ)
    (x : ((liftTable (actualKoszulFiniteProjectiveCohsTable31 F)).hom A B).X n) :
    ((nativeAllKoszulSecondStrictActual31 s Q Q₁ Q₂).map A B).app n
      ((Q₂.ingress.map A B).app n ((Q₁.ingress.map A B).app n x)) =
      (Q.ingress.map A.val B.val).app n x :=
  nativeAllKoszulSecondStrict_raw31 s Q Q₁ Q₂
    (fun A h => nativeAllKoszulPerfectLabel_of_acyclic31 s A.val h) A B n x

theorem nativeAllKoszulSecondStrictActual_epsilon31 (A : actualKoszulFiniteProjectiveObj31 F)
    (h : nativeKoszulPerfectProjectiveLabel31 s A) :
    ((nativeAllKoszulSecondStrictActual31 s Q Q₁ Q₂).map A A).app (-1) (Q₂.epsilon A h) =
      Q.epsilon A.val ((nativeAllKoszulPerfectLabel_of_projectiveLabel31 s A).2 h) :=
  nativeAllKoszulSecondStrict_epsilon31 s Q Q₁ Q₂
    (fun A h => nativeAllKoszulPerfectLabel_of_acyclic31 s A.val h) A h

#print axioms nativeAllKoszulSecondStrictActual31
#print axioms nativeAllKoszulSecondStrictActual_raw31
#print axioms nativeAllKoszulSecondStrictActual_epsilon31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
