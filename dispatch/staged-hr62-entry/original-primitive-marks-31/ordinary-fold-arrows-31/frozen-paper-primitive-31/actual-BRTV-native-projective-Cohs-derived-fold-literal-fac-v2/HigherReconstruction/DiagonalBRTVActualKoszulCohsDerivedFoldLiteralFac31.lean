import HigherReconstruction.DiagonalBRTVActualKoszulCohsDerivedFold31
import HigherReconstruction.DiagonalBRTVOriginalTableClosedZeroLocalizationDataValue31

/-! Connect the exact projected construction to the already verified
strict Fold functor, without definitionally expanding the entire
cohomology category in a new reflexivity goal. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian BoundedCoh PointRecovery.Morita CategoryTheory
universe u
variable {k I : Type u} [Field k] [Fintype I]

theorem actualKoszulCohsStrictFoldInversionData_val31 (F : P k I) :
    (actualKoszulCohsStrictFoldInversionData31 F).val = actualKoszulCohsStrictFold31 F := by
  unfold actualKoszulCohsStrictFoldInversionData31
  rw [Table.originalStrictClosedZero_inversionData_val31]
  unfold actualKoszulCohsStrictFold31 actualKoszulCohsStrictToHZero31 actualCohsFoldLiteralHZeroFunctor31
  rfl

theorem actualKoszulCohsDerivedFold_fac31 (F : P k I) :
    actualKoszulCohsProjectiveQ31 F ⋙ actualKoszulCohsDerivedFold31 F = actualKoszulCohsStrictFold31 F :=
  (actualKoszulCohsDerivedFold_dataFac31 F).trans (actualKoszulCohsStrictFoldInversionData_val31 F)

#print axioms actualKoszulCohsStrictFoldInversionData_val31
#print axioms actualKoszulCohsDerivedFold_fac31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
