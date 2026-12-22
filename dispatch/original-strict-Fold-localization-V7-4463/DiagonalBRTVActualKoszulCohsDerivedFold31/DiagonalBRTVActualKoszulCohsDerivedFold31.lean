import HigherReconstruction.DiagonalBRTVActualKoszulCohsStrictFoldInverts31

/-! The ordinary native Fold map descends through the very same
termwise projective strict quasi localization. This is an ordinary
functor, not a dg comparison or an equivalence declaration. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian BoundedCoh PointRecovery.Morita CategoryTheory
universe u
variable {k I : Type u} [Field k] {F : P k I}

variable [Fintype I]

def actualKoszulCohsDerivedFold31 (F : P k I) :
    actualKoszulCohsProjectiveDerived31 F ⥤ Table.OriginalHZeroObj31 (Z2.literal (algebraMap k (P k I)) F).dg :=
  let d := actualKoszulCohsStrictFoldInversionData31 F
  Localization.Construction.lift d.val d.property

theorem actualKoszulCohsDerivedFold_dataFac31 (F : P k I) :
    actualKoszulCohsProjectiveQ31 F ⋙ actualKoszulCohsDerivedFold31 F =
      (actualKoszulCohsStrictFoldInversionData31 F).val :=
  Localization.Construction.fac _ (actualKoszulCohsStrictFoldInversionData31 F).property

#print axioms actualKoszulCohsDerivedFold31
#print axioms actualKoszulCohsDerivedFold_dataFac31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
