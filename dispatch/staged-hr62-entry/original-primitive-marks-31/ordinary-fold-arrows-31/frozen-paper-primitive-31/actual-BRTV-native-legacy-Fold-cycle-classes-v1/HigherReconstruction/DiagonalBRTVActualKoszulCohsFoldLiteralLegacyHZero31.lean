import HigherReconstruction.DiagonalBRTVActualKoszulCohsFoldLiteralLegacyCycle31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsStrictFoldInversionArgument31

/-! Read the original Fold localization data's class on every strict projective arrow as the legacy literal Fold closed cycle in the very same table. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian BoundedCoh PointRecovery.Morita CategoryTheory
universe u
variable {k I : Type u} [Field k] [Fintype I] {F : P k I}

theorem actualKoszulCohsStrictFoldDataClass_legacy31 {A B : actualKoszulFiniteProjectiveObj31 F} (f : A ⟶ B) :
    actualKoszulCohsStrictFoldDataClass31 (A:=A) (B:=B) f =
      Table.degreeZero (actualCohsFoldLiteralLegacyCycle31 (A:=A) (B:=B) (show A.val ⟶ B.val from f)) :=
  (actualKoszulCohsStrictFoldDataClass_read31 (A:=A) (B:=B) f).trans
    (congrArg Table.degreeZero (actualCohsFoldLiteral_legacyCycle31 (A:=A) (B:=B)
      (show A.val ⟶ B.val from f)))

#print axioms actualKoszulCohsStrictFoldDataClass_legacy31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
