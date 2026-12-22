import HigherReconstruction.DiagonalBRTVStrictConeFunctorPreservesShifts31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsFirstDrinfeldLiftPre31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsFirstDrinfeldFoldLift31

/-! The actual chosen sized first quotient has all integral shifts.
Applying the same strict ingress twice keeps them in the second free
quotient as well, independently of the two ordinary localization laws. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian BoundedCoh PointRecovery.Morita
universe u
variable {k I : Type u} [Field k] {F : P k I}

theorem actualKoszulCohsFirstDrinfeldLiftShifts31 (Q : ActualKoszulCohsFirstDrinfeldLiftModel31 F) :
    Q.dg.Shifts :=
  Q.shifts31 (actualKoszulCohsFirstDrinfeldLiftAmbientPre31 F).1

theorem actualKoszulCohsSecondDrinfeldLiftShifts31 (Q : ActualKoszulCohsFirstDrinfeldLiftModel31 F)
    {Acy : actualKoszulFiniteProjectiveObj31 F → Prop}
    (Q₂ : Table.ExactDrinfeldFreeModel31.{u,u+1,u+1,u+1} Q.dg Acy) : Q₂.dg.Shifts :=
  Q₂.shifts31 (actualKoszulCohsFirstDrinfeldLiftShifts31 Q)

#print axioms actualKoszulCohsFirstDrinfeldLiftShifts31
#print axioms actualKoszulCohsSecondDrinfeldLiftShifts31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
