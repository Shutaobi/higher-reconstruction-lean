import HigherReconstruction.DiagonalBRTVActualKoszulCohsStrictToHZero31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsFoldLiteralQuasiInvertible31
import HigherReconstruction.DiagonalBRTVOriginalTableClosedZeroLocalizationGlue31

/-! The fully typed IsInvertedBy specialization for the actual
strict projective functor and the fixed original literal model. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian BoundedCoh PointRecovery.Morita CategoryTheory
universe u
variable {k I : Type u} [Field k] [Fintype I]

theorem actualKoszulCohsStrictFold_inverts31 (F : P k I) :
    (actualKoszulCohsProjectiveQuasi31 F).IsInvertedBy (actualKoszulCohsStrictFold31 F) :=
  Table.originalStrictClosedZero_inverts31 (actualKoszulFiniteProjectiveCohsTable31 F)
    (Z2.literal (algebraMap k (P k I)) F).dg (actualKoszulCohsProjectiveQuasi31 F) id
    (fun {A B} f => actualCohsFoldSourceStrictCycle31 (A:=A) (B:=B) f)
    (fun _ => rfl) (fun {_ _ _} f g => actualKoszulCohsSourceStrictCycle_comp31 f g)
    (actualCohsFoldLiteralReadback31 F)
    (fun {A B} f hf => actualCohsFoldLiteral_quasiInvertible31 (A:=A) (B:=B) f hf)

#print axioms actualKoszulCohsStrictFold_inverts31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
