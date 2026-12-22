import HigherReconstruction.DiagonalBRTVStrictClosedLiftHZeroDirectCone31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsFirstDrinfeldLiftStrictDirect31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsProjectiveConeMatrix31

/-! Actual numerator cone directly from the generic semantic
comparison, not by re-elaborating a native map equality. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open CategoryTheory FormalDiagonalHessian BoundedCoh PointRecovery.Morita
universe u
variable {k I : Type u} [Field k] {F : P k I}
variable (Q : ActualKoszulCohsFirstDrinfeldLiftModel31 F)

theorem actualKoszulCohsFirstDrinfeldLiftStrictDirectNumeratorCone31
    {A B : actualKoszulFiniteProjectiveObj31 F} (f : A ⟶ B) :
    Q.dg.ConeOverClass31
      (show Q.dg.Hom A B 0 from (actualKoszulCohsFirstDrinfeldLiftStrictDirect31 Q).map f)
      (actualKoszulCohsProjectiveCone31 f) := by
  let c : (actualKoszulFiniteProjectiveCohsTable31 F).Test A B (actualKoszulCohsProjectiveCone31 f) :=
    actualKoszulCohsProjectiveConeTest31 f
  unfold actualKoszulCohsFirstDrinfeldLiftStrictDirect31
  exact TableHomLift31.strictClosedLiftHZeroDirect_cone31
    (L:=actualKoszulFiniteProjectiveCohsTable31 F) (M:=Q.dg) (C:=actualKoszulFiniteProjectiveObj31 F)
    (X:=A) (Y:=B) (Z:=actualKoszulCohsProjectiveCone31 f) Q.ingress id
      (fun {_ _} g => actualCohsFoldSourceStrictCycle31 g) (fun _ => rfl)
      (fun {_ _ _} g t => actualKoszulCohsSourceStrictCycle_comp31 g t)
      f c (actualKoszulCohsProjectiveConeTest_f31 f) (actualKoszulCohsProjectiveConeMatrix31 f)

#print axioms actualKoszulCohsFirstDrinfeldLiftStrictDirectNumeratorCone31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
