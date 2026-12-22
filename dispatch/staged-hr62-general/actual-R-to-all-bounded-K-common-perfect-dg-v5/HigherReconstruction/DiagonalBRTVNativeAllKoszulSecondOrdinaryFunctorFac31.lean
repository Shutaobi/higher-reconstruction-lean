import HigherReconstruction.DiagonalBRTVNativeAllKoszulSecondStrictActualOrdinaryArrow31
import HigherReconstruction.DiagonalBRTVNativeAllKoszulOrdinaryIngressMapValue31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsSecondDrinfeldFoldLiftNativeComparison31
import HigherReconstruction.DiagonalBRTVNestedLiftedHZeroClass31

/-! Read second-ingress ordinary classes by a typed nested chain
application. No large categorical projection is unfolded in the
closed-value comparison. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian BoundedCoh KoszulBounded31 PointRecovery.Morita
open DiagonalClasses (onH)
open TableHomLift31 (strictConeFunctorHZero31 liftHZeroEquiv31 nestedLiftedHZeroClass31)
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F) (Q : NativeAllKoszulPerfectFree31 s)
variable (Q₁ : ActualKoszulCohsFirstDrinfeldLiftModel31 F)
variable (Q₂ : ActualKoszulCohsSecondDrinfeldLiftModel31 s Q₁)
set_option maxRecDepth 4700

private def nativeAllKoszulSecondPreMapValue31 {A B : actualKoszulFiniteProjectiveObj31 F} (f : A ⟶ B) :
    Q.dg.Hom A.val B.val 0 :=
  onH ((nativeAllKoszulSecondStrictActual31 s Q Q₁ Q₂).map A B) 0
    (onH (Q₂.ingress.map A B) 0 (onH (Q₁.ingress.map A B) 0
      (liftHZeroEquiv31 (actualKoszulFiniteProjectiveCohsTable31 F) A B
        (Table.degreeZero (actualCohsFoldSourceStrictCycle31 f)))))

theorem nativeAllKoszulSecondOrdinary_mapValue_fac31
    {A B : actualKoszulFiniteProjectiveObj31 F} (f : A ⟶ B) :
    nativeAllKoszulSecondPreMapValue31 s Q Q₁ Q₂ f =
      nativeAllKoszulOrdinaryIngress_mapValue31 s Q (show A.val ⟶ B.val from f) :=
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
  NatIso.ofComponents (fun A => Iso.refl (⟨A.val⟩ : Table.OriginalHZeroObj31 Q.dg)) (by
    intro A B f
    change nativeAllKoszulSecondPreMapValue31 s Q Q₁ Q₂ f ≫ 𝟙 (⟨B.val⟩ : Table.OriginalHZeroObj31 Q.dg) =
      𝟙 (⟨A.val⟩ : Table.OriginalHZeroObj31 Q.dg) ≫
        (nativeAllKoszulOrdinaryIngress31 s Q).map (show A.val ⟶ B.val from f)
    rw [CategoryTheory.Category.comp_id,CategoryTheory.Category.id_comp,nativeAllKoszulOrdinaryIngress_read31]
    exact nativeAllKoszulSecondOrdinary_mapValue_fac31 s Q Q₁ Q₂ f)

#print axioms nativeAllKoszulSecondOrdinary_mapValue_fac31
#print axioms nativeAllKoszulSecondOrdinary_functor_iso31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
