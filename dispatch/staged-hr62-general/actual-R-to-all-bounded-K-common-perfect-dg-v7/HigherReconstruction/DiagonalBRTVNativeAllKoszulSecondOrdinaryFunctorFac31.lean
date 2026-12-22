import HigherReconstruction.DiagonalBRTVNativeAllKoszulSecondStrictActualOrdinaryArrow31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsSecondDrinfeldFoldLiftNativeComparison31
import HigherReconstruction.DiagonalBRTVNestedLiftedHZeroClass31
import HigherReconstruction.DiagonalBRTVStrictClosedLiftHZeroTripleBox31

/-! Compare exact boxed ordinary map records first, then rewrite
their already verified generic functor compositions. No nested
concrete categorical .map normalization is needed. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian BoundedCoh KoszulBounded31 PointRecovery.Morita
open TableHomLift31
  (strictConeFunctorHZero31 nestedLiftedHZeroClass31 BoxedHZeroMaps31
    strictClosedLiftHZeroPrecompBox31 strictClosedLiftHZeroPrecompBox_eq31
    strictClosedLiftHZeroTripleBox31 strictClosedLiftHZeroTripleBox_eq31)
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F) (Q : NativeAllKoszulPerfectFree31 s)
variable (Q₁ : ActualKoszulCohsFirstDrinfeldLiftModel31 F)
variable (Q₂ : ActualKoszulCohsSecondDrinfeldLiftModel31 s Q₁)
set_option maxRecDepth 4700

private abbrev allKoszulRightSourceBox31 :
    BoxedHZeroMaps31 Q.dg (fun A : actualKoszulFiniteProjectiveObj31 F => A.val) :=
  strictClosedLiftHZeroTripleBox31 (L:=actualKoszulFiniteProjectiveCohsTable31 F)
    Q₁.ingress Q₂.ingress (nativeAllKoszulSecondStrictActual31 s Q Q₁ Q₂)
      id (fun {_ _} f => actualCohsFoldSourceStrictCycle31 f) (fun _ => rfl)
      (fun {_ _ _} f g => actualKoszulCohsSourceStrictCycle_comp31 f g)

private abbrev allKoszulRightTargetBox31 :
    BoxedHZeroMaps31 Q.dg (fun A : actualKoszulFiniteProjectiveObj31 F => A.val) :=
  strictClosedLiftHZeroPrecompBox31 (L:=actualKoszulCohsTable31 F)
    Q.ingress id (fun {_ _} f => nativeAllKoszulSourceStrictCycle31 f) (fun _ => rfl)
    (fun {_ _ _} f g => nativeAllKoszulSourceStrictCycle_comp31 f g) (actualKoszulCohsStrictInclusion31 F)

theorem nativeAllKoszulSecondOrdinary_boxedValue31
    {A B : actualKoszulFiniteProjectiveObj31 F} (f : A ⟶ B) :
    (allKoszulRightSourceBox31 s Q Q₁ Q₂).map f = (allKoszulRightTargetBox31 s Q).map f :=
  nestedLiftedHZeroClass31 (Q₁.ingress.map A B) (Q₂.ingress.map A B)
    ((nativeAllKoszulSecondStrictActual31 s Q Q₁ Q₂).map A B)
    (Q.ingress.map A.val B.val)
    (actualCohsFoldSourceStrictCycle31 f) (nativeAllKoszulSourceStrictCycle31 (show A.val ⟶ B.val from f))
    (nativeAllKoszulSecondStrictActual_ordinary31 s Q Q₁ Q₂ f)

def nativeAllKoszulSecondOrdinary_functor_iso31 :
    actualKoszulCohsStrictToHZero31 F ⋙ (actualKoszulCohsFirstDrinfeldLiftIngressHZero31 Q₁ ⋙
      (actualKoszulCohsSecondDrinfeldHZeroIngress31 s Q₁ Q₂ ⋙
        strictConeFunctorHZero31 (nativeAllKoszulSecondStrictActual31 s Q Q₁ Q₂))) ≅
      actualKoszulCohsStrictInclusion31 F ⋙ nativeAllKoszulOrdinaryIngress31 s Q :=
  (eqToIso (strictClosedLiftHZeroTripleBox_eq31 (L:=actualKoszulFiniteProjectiveCohsTable31 F)
    Q₁.ingress Q₂.ingress (nativeAllKoszulSecondStrictActual31 s Q Q₁ Q₂)
    id (fun {_ _} f => actualCohsFoldSourceStrictCycle31 f) (fun _ => rfl)
    (fun {_ _ _} f g => actualKoszulCohsSourceStrictCycle_comp31 f g))).symm ≪≫
  eqToIso (BoxedHZeroMaps31.toFunctor_congr (allKoszulRightSourceBox31 s Q Q₁ Q₂)
    (allKoszulRightTargetBox31 s Q) (fun {_ _} f => nativeAllKoszulSecondOrdinary_boxedValue31 s Q Q₁ Q₂ f)) ≪≫
  eqToIso (strictClosedLiftHZeroPrecompBox_eq31 (L:=actualKoszulCohsTable31 F)
    Q.ingress id (fun {_ _} f => nativeAllKoszulSourceStrictCycle31 f) (fun _ => rfl)
    (fun {_ _ _} f g => nativeAllKoszulSourceStrictCycle_comp31 f g) (actualKoszulCohsStrictInclusion31 F))

#print axioms nativeAllKoszulSecondOrdinary_boxedValue31
#print axioms nativeAllKoszulSecondOrdinary_functor_iso31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
