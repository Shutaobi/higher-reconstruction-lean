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

theorem actualKoszulCohsDerivedFold_fac31 (F : P k I) :
    actualKoszulCohsProjectiveQ31 F ⋙ actualKoszulCohsDerivedFold31 F = actualKoszulCohsStrictFold31 F :=
  (Localization.Construction.fac _ (actualKoszulCohsStrictFoldInversionData31 F).property).trans
    (actualKoszulCohsStrictFoldInversionData_val31 F)

#print axioms actualKoszulCohsDerivedFold31
#print axioms actualKoszulCohsDerivedFold_fac31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
