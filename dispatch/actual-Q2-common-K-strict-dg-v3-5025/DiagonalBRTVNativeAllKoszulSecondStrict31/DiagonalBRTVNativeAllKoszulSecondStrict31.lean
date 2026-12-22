import HigherReconstruction.DiagonalBRTVNativeAllKoszulFirstStrict31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsSecondDrinfeldFoldLift31

/-! The genuine second strict extension uses the literal same
perfect generator on each original Q₂ label. The raw two-ingress
readback is the full projective inclusion on the exact carrier. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian BoundedCoh KoszulBounded31 PointRecovery.Morita
open TableHomLift31 (liftTable)
universe u
variable {k I R : Type u} [Field k] [Fintype I] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F) (Q : NativeAllKoszulPerfectFree31 s)
variable (Q₁ : ActualKoszulCohsFirstDrinfeldLiftModel31 F)
variable (Q₂ : ActualKoszulCohsSecondDrinfeldLiftModel31 s Q₁)
variable (hAcyc : NativeAllKoszulAcyclicMarker31 s)
set_option maxRecDepth 4700

def nativeAllKoszulSecondStrictExtension31 :
    Table.ExactDrinfeldStrictExtension31 Q₂.ingress
      (nativeAllKoszulFirstStrict31 s Q Q₁ hAcyc) Q₂.epsilon
      (fun A h => Q.epsilon A.val ((nativeAllKoszulPerfectLabel_of_projectiveLabel31 s A).2 h)) :=
  Q₂.extend Q.dg (fun A => A.val) (nativeAllKoszulFirstStrict31 s Q Q₁ hAcyc)
    (fun A h => Q.epsilon A.val ((nativeAllKoszulPerfectLabel_of_projectiveLabel31 s A).2 h))
    (fun A h => Q.d_epsilon A.val ((nativeAllKoszulPerfectLabel_of_projectiveLabel31 s A).2 h))

def nativeAllKoszulSecondStrict31 :
    Table.StrictConeFunctor31 Q₂.dg Q.dg (fun A => A.val) :=
  (nativeAllKoszulSecondStrictExtension31 s Q Q₁ Q₂ hAcyc).extension

omit [Fintype I] in
theorem nativeAllKoszulSecondStrict_raw31
    (A B : actualKoszulFiniteProjectiveObj31 F) (n : ℤ)
    (x : ((liftTable (actualKoszulFiniteProjectiveCohsTable31 F)).hom A B).X n) :
    ((nativeAllKoszulSecondStrict31 s Q Q₁ Q₂ hAcyc).map A B).app n
      ((Q₂.ingress.map A B).app n ((Q₁.ingress.map A B).app n x)) =
      (Q.ingress.map A.val B.val).app n x :=
  ((nativeAllKoszulSecondStrictExtension31 s Q Q₁ Q₂ hAcyc).onSource A B n
    ((Q₁.ingress.map A B).app n x)).trans (nativeAllKoszulFirstStrict_source31 s Q Q₁ hAcyc A B n x)

omit [Fintype I] in
theorem nativeAllKoszulSecondStrict_epsilon31 (A : actualKoszulFiniteProjectiveObj31 F)
    (h : nativeKoszulPerfectProjectiveLabel31 s A) :
    ((nativeAllKoszulSecondStrict31 s Q Q₁ Q₂ hAcyc).map A A).app (-1) (Q₂.epsilon A h) =
      Q.epsilon A.val ((nativeAllKoszulPerfectLabel_of_projectiveLabel31 s A).2 h) :=
  (nativeAllKoszulSecondStrictExtension31 s Q Q₁ Q₂ hAcyc).onEpsilon A h

#print axioms nativeAllKoszulSecondStrictExtension31
#print axioms nativeAllKoszulSecondStrict31
#print axioms nativeAllKoszulSecondStrict_raw31
#print axioms nativeAllKoszulSecondStrict_epsilon31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
