import HigherReconstruction.DiagonalBRTVActualKoszulCohsFirstDrinfeldLiftPre31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsFirstConeDenominator31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsFirstDrinfeldFoldLiftHZero31
import Mathlib.CategoryTheory.Localization.Predicate

/-! Apply the named first Drinfeld ordinary theorem to the actual
lifted source. The external argument is for the same §3.1 literal
free quotient Q and its own ingress. We supply actual ambient and
acyclic full subcategory pretriangulation and identify its exact
native cone-denominator property; free extension alone is not
treated as a proof of the named theorem. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open CategoryTheory FormalDiagonalHessian BoundedCoh PointRecovery.Morita
open TableHomLift31 (liftTable)
universe u
variable {k I : Type u} [Field k] {F : P k I}

theorem actualKoszulCohsFirstDrinfeldLift_applyNamedVerdier31
    (Q : ActualKoszulCohsFirstDrinfeldLiftModel31 F)
    (hNamed : (liftTable (actualKoszulFiniteProjectiveCohsTable31 F)).Pretriangulated →
      ((liftTable (actualKoszulFiniteProjectiveCohsTable31 F)).full
        (fun A : ActualKoszulCohsAcyclicObj31 F => A.val)).Pretriangulated →
        (actualKoszulCohsFirstDrinfeldLiftIngressHZero31 Q).IsLocalization
          ((actualKoszulCohsChosenAcyclicConeProperty31 F).map (actualKoszulCohsStrictToHZero31 F))) :
    (actualKoszulCohsFirstDrinfeldLiftIngressHZero31 Q).IsLocalization (actualKoszulCohsHZeroQuasi31 F) := by
  rw [actualKoszulCohsHZeroQuasi_eq_chosenAcyclicCone31]
  exact hNamed (actualKoszulCohsFirstDrinfeldLiftAmbientPre31 F) (actualKoszulCohsFirstDrinfeldLiftAcyclicPre31 F)

#print axioms actualKoszulCohsFirstDrinfeldLift_applyNamedVerdier31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
