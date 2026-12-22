import HigherReconstruction.DiagonalBRTVExactDrinfeldIngressSplitInvert31
import HigherReconstruction.DiagonalBRTVTableHomLiftSplitTest31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsProjectiveConeMatrix31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsFirstDrinfeldFoldLift31

/-! The actual original quasi map has the original cone witness
lifted to the first dg ingress; no ordinary functor reduction
is used in this leaf. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open CategoryTheory FormalDiagonalHessian BoundedCoh PointRecovery.Morita
open TableHomLift31 (upTest31 upSplitCone31)
open DiagonalClasses (onH)
universe u
variable {k I : Type u} [Field k] {F : P k I}
variable (Q : ActualKoszulCohsFirstDrinfeldLiftModel31 F)
variable {A B : actualKoszulFiniteProjectiveObj31 F} (f : A ⟶ B)

theorem actualKoszulCohsFirstDrinfeldLiftConeClassInvertible31
    (hf : actualKoszulCohsProjectiveQuasi31 F f) :
    Q.dg.Invertible (onH (Q.ingress.map A B) 0
      (Table.degreeZero (upTest31 (actualKoszulCohsProjectiveConeTest31 f)).f)) :=
  Q.ingressClassInvertibleOfSplit31 _
    (upSplitCone31 (actualKoszulCohsProjectiveConeMatrix31 f))
    ((actualKoszulCohsProjectiveCone_acyclic_iff31 f).mpr hf)

#print axioms actualKoszulCohsFirstDrinfeldLiftConeClassInvertible31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
