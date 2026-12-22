import HigherReconstruction.DiagonalBRTVActualKoszulCohsFirstDrinfeldLiftStrictDirectMapRead31
import HigherReconstruction.DiagonalBRTVTableHomLiftSplitTest31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsProjectiveConeMatrix31

/-! Carry the actual native numerator cone by the actual strict
ingress; use its exact one-layer strict-map readback. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open CategoryTheory FormalDiagonalHessian BoundedCoh PointRecovery.Morita
universe u
variable {k I : Type u} [Field k] {F : P k I}
variable (Q : ActualKoszulCohsFirstDrinfeldLiftModel31 F)

open TableHomLift31 (upTest31 upSplitCone31)
open DiagonalClasses (onH_cls)

theorem actualKoszulCohsFirstDrinfeldLiftStrictDirectNumeratorCone31
    {A B : actualKoszulFiniteProjectiveObj31 F} (f : A ⟶ B) :
    Q.dg.ConeOverClass31
      (show Q.dg.Hom A B 0 from (actualKoszulCohsFirstDrinfeldLiftStrictDirect31 Q).map f)
      (actualKoszulCohsProjectiveCone31 f) := by
  let c := upTest31 (actualKoszulCohsProjectiveConeTest31 f)
  let d := upSplitCone31 (actualKoszulCohsProjectiveConeMatrix31 f)
  let t := Q.ingress.pushTest c
  refine ⟨t,?_,(Q.ingress.pushSplit d).represents⟩
  exact (onH_cls (Q.ingress.map A B) c.f).symm.trans
    (actualKoszulCohsFirstDrinfeldLiftStrictDirectMapConeClass31 Q f).symm

#print axioms actualKoszulCohsFirstDrinfeldLiftStrictDirectNumeratorCone31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
