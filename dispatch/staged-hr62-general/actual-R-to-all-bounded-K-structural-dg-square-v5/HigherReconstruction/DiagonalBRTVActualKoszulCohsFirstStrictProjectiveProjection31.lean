import HigherReconstruction.DiagonalBRTVActualKoszulCohsFirstDrinfeldRProjectiveRead31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsProjectiveComparisonEquiv31

/-! The named first dg ingress on its actual projective strict
arrows factors through the physically verified projective ordinary
localization. No appeal to class-surjectivity is needed. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open CategoryTheory FormalDiagonalHessian BoundedCoh PointRecovery.Morita
universe u
variable {k I : Type u} [Field k] [Fintype I] {F : P k I}
variable (Q : ActualKoszulCohsFirstDrinfeldLiftModel31 F) (a : Affine F)
variable (h₁ : (actualKoszulCohsFirstDrinfeldLiftIngressHZero31 Q).IsLocalization
  (actualKoszulCohsHZeroQuasi31 F))
set_option maxRecDepth 4700

def actualKoszulCohsFirstStrictProjectiveEquiv31 :
    actualKoszulCohsProjectiveDerived31 F ≌ Table.OriginalHZeroObj31 Q.dg :=
  (actualKoszulCohsProjectiveComparisonEquiv31 a).trans
    (actualKoszulCohsFirstDrinfeldLiftNativeEquiv31 Q a h₁).symm

def actualKoszulCohsFirstStrictProjectiveFac31 :
    Fibre.actualKoszulCohsFirstDrinfeldProjectiveIn31 Q ≅
      actualKoszulCohsProjectiveQ31 F ⋙ (actualKoszulCohsFirstStrictProjectiveEquiv31 Q a h₁).functor := by
  let P := actualKoszulCohsProjectiveQ31 F
  let E := actualKoszulCohsProjectiveComparisonEquiv31 a
  let B := actualKoszulCohsFirstDrinfeldLiftNativeEquiv31 Q a h₁
  let J := Fibre.actualKoszulCohsFirstDrinfeldProjectiveIn31 Q
  let j : J ⋙ B.functor ≅ actualKoszulCohsStrictInclusion31 F ⋙ q31 F :=
    Fibre.actualKoszulCohsFirstDrinfeldNativeStrictFac31 Q a h₁
  let p : P ⋙ E.functor ≅ actualKoszulCohsStrictInclusion31 F ⋙ q31 F :=
    eqToIso (actualKoszulCohsProjectiveComparison_fac31 F)
  exact (Functor.rightUnitor J).symm ≪≫ Functor.isoWhiskerLeft J B.unitIso ≪≫
    (Functor.associator J B.functor B.inverse).symm ≪≫
    Functor.isoWhiskerRight (j ≪≫ p.symm) B.inverse ≪≫
    Functor.associator P E.functor B.inverse

#print axioms actualKoszulCohsFirstStrictProjectiveEquiv31
#print axioms actualKoszulCohsFirstStrictProjectiveFac31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
