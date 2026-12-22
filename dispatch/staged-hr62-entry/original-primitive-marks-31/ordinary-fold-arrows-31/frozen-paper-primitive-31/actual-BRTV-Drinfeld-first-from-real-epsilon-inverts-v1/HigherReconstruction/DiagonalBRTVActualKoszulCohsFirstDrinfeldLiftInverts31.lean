import HigherReconstruction.DiagonalBRTVActualKoszulCohsFirstDrinfeldLiftStrictInvert31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsHZeroDerivedMaps31

/-! Inversion of the exact chosen first denominator family is an
internal consequence of the actual quotient epsilon. The universal
property of this localization is still Drinfeld's named input. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open CategoryTheory FormalDiagonalHessian BoundedCoh PointRecovery.Morita
universe u
variable {k I : Type u} [Field k] {F : P k I}

theorem actualKoszulCohsFirstDrinfeldLiftInverts31 (Q : ActualKoszulCohsFirstDrinfeldLiftModel31 F) :
    (actualKoszulCohsHZeroQuasi31 F).IsInvertedBy (actualKoszulCohsFirstDrinfeldLiftIngressHZero31 Q) := by
  apply (MorphismProperty.IsInvertedBy.map_iff (actualKoszulCohsProjectiveQuasi31 F)
    (actualKoszulCohsStrictToHZero31 F) (actualKoszulCohsFirstDrinfeldLiftIngressHZero31 Q)).mpr
  intro A B f hf
  exact actualKoszulCohsFirstDrinfeldLiftStrictQuasiIsIso31 Q f hf

#print axioms actualKoszulCohsFirstDrinfeldLiftInverts31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
