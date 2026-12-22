import HigherReconstruction.DiagonalBRTVActualKoszulCohsFirstDrinfeldRProjectiveRead31
import HigherReconstruction.DiagonalBRTVConeOverClassFunctorArrowDisplay31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsFirstDrinfeldLiftStrictDirectNumeratorCone31

/-! Re-express the actual strict numerator cone for the original
two-ingress projective functor in isolation, before any R-derived
display is introduced. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open CategoryTheory FormalDiagonalHessian PointRecovery.Morita
universe u
variable {k I : Type u} [Field k] {F : P k I}
variable (Q : ActualKoszulCohsFirstDrinfeldLiftModel31 F)
set_option maxRecDepth 4300

theorem actualKoszulCohsFirstProjectiveIn_numeratorCone31
    {A B : actualKoszulFiniteProjectiveObj31 F} (g : A ⟶ B) :
    Q.dg.ConeOverClass31 (X:=A) (Y:=B) ((Fibre.actualKoszulCohsFirstDrinfeldProjectiveIn31 Q).map g)
      (actualKoszulCohsProjectiveCone31 g) :=
  Table.coneOverClass_of_functorArrowDisplay31
    (Fibre.actualKoszulCohsFirstDrinfeldProjectiveIn31 Q)
    (actualKoszulCohsFirstDrinfeldLiftStrictDirect31 Q)
    (actualKoszulCohsFirstDrinfeldLiftStrictDirect_eq31 Q) g (Iso.refl _)
    (actualKoszulCohsFirstDrinfeldLiftStrictDirectNumeratorCone31 Q g)

#print axioms actualKoszulCohsFirstProjectiveIn_numeratorCone31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
