import HigherReconstruction.DiagonalBRTVActualKoszulCohsStrictToHZero31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsStrictFoldInvertibleAt31
import HigherReconstruction.DiagonalBRTVOriginalTableClosedZeroLocalizationData31

/-! The fully typed IsInvertedBy specialization for the actual
strict projective functor and the fixed original literal model. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian BoundedCoh PointRecovery.Morita CategoryTheory
universe u
variable {k I : Type u} [Field k] [Fintype I]

def actualKoszulCohsStrictFoldInversionData31 (F : P k I) :
    {G : actualKoszulFiniteProjectiveObj31 F ⥤
       Table.OriginalHZeroObj31 (Z2.literal (algebraMap k (P k I)) F).dg //
       (actualKoszulCohsProjectiveQuasi31 F).IsInvertedBy G} :=
  Table.originalStrictClosedZero_inversionData31 (actualKoszulFiniteProjectiveCohsTable31 F)
    (Z2.literal (algebraMap k (P k I)) F).dg (actualKoszulCohsProjectiveQuasi31 F) id
    (fun {A B} f => actualCohsFoldSourceStrictCycle31 (A:=A) (B:=B) f)
    (fun _ => rfl) (fun {_ _ _} f g => actualKoszulCohsSourceStrictCycle_comp31 f g)
    (actualCohsFoldLiteralReadback31 F)
    (fun ⦃A B⦄ f hf => actualKoszulCohsStrictFold_invertibleAt31 (F:=F) (A:=A) (B:=B) f hf)

theorem actualKoszulCohsStrictFoldInversionData_val31 (F : P k I) :
    (actualKoszulCohsStrictFoldInversionData31 F).val = actualKoszulCohsStrictFold31 F := rfl

#print axioms actualKoszulCohsStrictFoldInversionData31
#print axioms actualKoszulCohsStrictFoldInversionData_val31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
