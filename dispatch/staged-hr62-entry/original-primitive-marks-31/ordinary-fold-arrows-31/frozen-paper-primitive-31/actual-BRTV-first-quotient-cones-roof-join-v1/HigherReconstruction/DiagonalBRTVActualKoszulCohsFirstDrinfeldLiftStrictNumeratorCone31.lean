import HigherReconstruction.DiagonalBRTVActualKoszulCohsFirstDrinfeldLiftStrictMapRead31
import HigherReconstruction.DiagonalBRTVTableHomLiftSplitTest31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsProjectiveConeMatrix31

/-! The strict numerator of a Q₁ roof has its same native
represented cone after the actual lifted strict ingress. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open CategoryTheory FormalDiagonalHessian BoundedCoh PointRecovery.Morita
open TableHomLift31 (upTest31 upSplitCone31)
open DiagonalClasses (onH_cls)
universe u
variable {k I : Type u} [Field k] {F : P k I}

theorem actualKoszulCohsFirstDrinfeldLiftStrictNumeratorCone31
    (Q : ActualKoszulCohsFirstDrinfeldLiftModel31 F)
    {A B : actualKoszulFiniteProjectiveObj31 F} (f : A ⟶ B) :
    Q.dg.ConeOverClass31
      (show Q.dg.Hom A B 0 from
        (actualKoszulCohsStrictToHZero31 F ⋙ actualKoszulCohsFirstDrinfeldLiftIngressHZero31 Q).map f)
      (actualKoszulCohsProjectiveCone31 f) := by
  let c := upTest31 (actualKoszulCohsProjectiveConeTest31 f)
  let d := upSplitCone31 (actualKoszulCohsProjectiveConeMatrix31 f)
  let t := Q.ingress.pushTest c
  refine ⟨t,?_,(Q.ingress.pushSplit d).represents⟩
  refine (onH_cls (Q.ingress.map A B) c.f).symm.trans ?_
  exact (actualKoszulCohsFirstDrinfeldLiftStrictMapConeClass31 Q f).symm

#print axioms actualKoszulCohsFirstDrinfeldLiftStrictNumeratorCone31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
