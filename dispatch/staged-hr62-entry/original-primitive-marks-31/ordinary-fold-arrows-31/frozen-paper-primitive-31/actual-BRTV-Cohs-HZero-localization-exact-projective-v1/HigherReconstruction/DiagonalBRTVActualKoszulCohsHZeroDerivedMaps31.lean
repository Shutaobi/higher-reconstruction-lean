import HigherReconstruction.DiagonalBRTVActualKoszulCohsHZeroToQProjFac31
import Mathlib.CategoryTheory.Localization.Predicate

/-! Map the image of exact genuine projective quasi-isomorphisms in H⁰ both ways through the original projective localization; no additional quotient model is taken to be equivalent by assumption. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open CategoryTheory FormalDiagonalHessian BoundedCoh PointRecovery.Morita
universe u v w
variable {k I : Type u} [Field k] {F : P k I}

variable (F : P k I)

def actualKoszulCohsHZeroQuasi31 : MorphismProperty
    (Table.OriginalHZeroObj31 (actualKoszulFiniteProjectiveCohsTable31 F)) :=
  (actualKoszulCohsProjectiveQuasi31 F).map (actualKoszulCohsStrictToHZero31 F)

abbrev ActualKoszulCohsHZeroDerived31 := (actualKoszulCohsHZeroQuasi31 F).Localization

abbrev actualKoszulCohsHZeroQ31 : Table.OriginalHZeroObj31 (actualKoszulFiniteProjectiveCohsTable31 F) ⥤
    ActualKoszulCohsHZeroDerived31 F := (actualKoszulCohsHZeroQuasi31 F).Q

theorem actualKoszulCohsHZeroStrictInverts31 :
    (actualKoszulCohsProjectiveQuasi31 F).IsInvertedBy
      (actualKoszulCohsStrictToHZero31 F ⋙ actualKoszulCohsHZeroQ31 F) := by
  intro A B g hg
  exact (actualKoszulCohsHZeroQuasi31 F).Q_inverts ((actualKoszulCohsStrictToHZero31 F).map g)
    ((actualKoszulCohsProjectiveQuasi31 F).map_mem_map _ g hg)

theorem actualKoszulCohsHZeroQProjInverts31 :
    (actualKoszulCohsHZeroQuasi31 F).IsInvertedBy (actualKoszulCohsHZeroToQProj31 F) := by
  apply (MorphismProperty.IsInvertedBy.map_iff (actualKoszulCohsProjectiveQuasi31 F)
    (actualKoszulCohsStrictToHZero31 F) (actualKoszulCohsHZeroToQProj31 F)).2
  intro A B f hf
  change IsIso ((actualKoszulCohsHZeroToQProj31 F).map ((actualKoszulCohsStrictToHZero31 F).map f))
  rw [actualKoszulCohsHZeroToQProj_mapStrict31 f]
  exact (actualKoszulCohsProjectiveQuasi31 F).Q_inverts f hf

def actualKoszulCohsQProjToHZeroDerived31 :
    actualKoszulCohsProjectiveDerived31 F ⥤ ActualKoszulCohsHZeroDerived31 F :=
  Localization.Construction.lift _ (actualKoszulCohsHZeroStrictInverts31 F)

def actualKoszulCohsHZeroDerivedToQProj31 :
    ActualKoszulCohsHZeroDerived31 F ⥤ actualKoszulCohsProjectiveDerived31 F :=
  Localization.Construction.lift _ (actualKoszulCohsHZeroQProjInverts31 F)

theorem actualKoszulCohsQProjToHZeroDerived_fac31 :
    actualKoszulCohsProjectiveQ31 F ⋙ actualKoszulCohsQProjToHZeroDerived31 F =
      actualKoszulCohsStrictToHZero31 F ⋙ actualKoszulCohsHZeroQ31 F :=
  Localization.Construction.fac _ _

theorem actualKoszulCohsHZeroDerivedToQProj_fac31 :
    actualKoszulCohsHZeroQ31 F ⋙ actualKoszulCohsHZeroDerivedToQProj31 F =
      actualKoszulCohsHZeroToQProj31 F :=
  Localization.Construction.fac _ _

#print axioms actualKoszulCohsHZeroStrictInverts31
#print axioms actualKoszulCohsHZeroQProjInverts31
#print axioms actualKoszulCohsQProjToHZeroDerived_fac31
#print axioms actualKoszulCohsHZeroDerivedToQProj_fac31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
