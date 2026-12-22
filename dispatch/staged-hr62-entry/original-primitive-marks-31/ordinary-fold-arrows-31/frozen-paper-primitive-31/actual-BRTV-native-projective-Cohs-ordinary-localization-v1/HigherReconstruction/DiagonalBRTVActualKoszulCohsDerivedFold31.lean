import HigherReconstruction.DiagonalBRTVActualKoszulCohsStrictToHZero31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsFoldLiteralQuasi31

/-! The ordinary native Fold map descends through the very same
termwise projective strict quasi localization. This is an ordinary
functor, not a dg comparison or an equivalence declaration. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian BoundedCoh PointRecovery.Morita CategoryTheory
universe u
variable {k I : Type u} [Field k] {F : P k I}

variable [Fintype I]

theorem actualKoszulCohsStrictFold_inverts31 (F : P k I) :
    (actualKoszulCohsProjectiveQuasi31 F).IsInvertedBy (actualKoszulCohsStrictFold31 F) := by
  intro A B f h
  exact actualCohsFoldLiteral_quasiIsIso31 (show A.val ⟶ B.val from f) h

def actualKoszulCohsDerivedFold31 (F : P k I) :
    actualKoszulCohsProjectiveDerived31 F ⥤ Table.OriginalHZeroObj31 (Z2.literal (algebraMap k (P k I)) F).dg :=
  Localization.Construction.lift (actualKoszulCohsStrictFold31 F) (actualKoszulCohsStrictFold_inverts31 F)

theorem actualKoszulCohsDerivedFold_fac31 (F : P k I) :
    actualKoszulCohsProjectiveQ31 F ⋙ actualKoszulCohsDerivedFold31 F = actualKoszulCohsStrictFold31 F :=
  Localization.Construction.fac _ (actualKoszulCohsStrictFold_inverts31 F)

#print axioms actualKoszulCohsStrictFold_inverts31
#print axioms actualKoszulCohsDerivedFold31
#print axioms actualKoszulCohsDerivedFold_fac31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
