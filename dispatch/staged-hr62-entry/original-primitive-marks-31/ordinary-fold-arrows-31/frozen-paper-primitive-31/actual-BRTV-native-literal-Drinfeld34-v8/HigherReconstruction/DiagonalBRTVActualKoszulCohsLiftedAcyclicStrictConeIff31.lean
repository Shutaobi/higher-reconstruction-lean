import HigherReconstruction.DiagonalBRTVActualKoszulCohsAcyclicLiftedMatch31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsFirstLiftedStrictConeClass31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsFirstConeDenominator31
import HigherReconstruction.DiagonalBRTVNativeConeTestUniqueClass31

/-! Actual strict-arrow test: a represented acyclic cone on this exact
lifted class is equivalent to the actual native strict cone being
acyclic. The two cones represent the same original arrow, not merely
a class with the same source and target. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open CategoryTheory FormalDiagonalHessian BoundedCoh PointRecovery.Morita
open DiagonalEnriched (Acyclic)
open TableHomLift31 (liftTable liftHZeroEquiv31)
universe u
variable {k I : Type u} [Field k] {F : P k I}
variable {A B : actualKoszulFiniteProjectiveObj31 F}

theorem actualKoszulCohsLiftedAcyclic_strictCone_iff31 (g : A ⟶ B) :
    (∃ Z : actualKoszulFiniteProjectiveObj31 F,
       (liftTable (actualKoszulFiniteProjectiveCohsTable31 F)).ConeOverClass31
         (liftHZeroEquiv31 (actualKoszulFiniteProjectiveCohsTable31 F) A B
           (Table.degreeZero (actualCohsFoldSourceStrictCycle31 (A:=A) (B:=B) g))) Z ∧
       Acyclic Z.val.base.cochain) ↔
      actualKoszulCohsChosenAcyclicConeProperty31 F g := by
  constructor
  · rintro ⟨Z,hZ,hAZ⟩
    obtain ⟨m⟩ := Table.coneOverClass_match31 _
      (actualKoszulCohsFirstDrinfeldLiftConeOverStrictClass31 (A:=A) (B:=B) g) hZ
    exact actualKoszulCohs_acyclic_of_liftedMatch31
      (A:=actualKoszulCohsProjectiveCone31 g) (B:=Z) m hAZ
  · intro hg
    exact ⟨actualKoszulCohsProjectiveCone31 g,
      actualKoszulCohsFirstDrinfeldLiftConeOverStrictClass31 (A:=A) (B:=B) g,hg⟩

#print axioms actualKoszulCohsLiftedAcyclic_strictCone_iff31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
