import HigherReconstruction.DiagonalBRTVTableHomLiftClosedZeroConeImageId31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsLiftedAcyclicStrictConeIff31

/-! Pass the exact original raw cone iff as a whole dependent function,
with no lambda or native target-Hom application at the test field. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open CategoryTheory FormalDiagonalHessian BoundedCoh PointRecovery.Morita
open DiagonalEnriched (Acyclic)
open TableHomLift31 (StrictClosedZeroConeIdTest31)
universe u
variable {k I : Type u} [Field k]

theorem actualKoszulCohsFirstAcyclicRawConeTest31 (F : P k I) :
    StrictClosedZeroConeIdTest31 (actualKoszulFiniteProjectiveCohsTable31 F)
      (fun A => Acyclic A.val.base.cochain)
      (fun {_ _} g => actualCohsFoldSourceStrictCycle31 g)
      (actualKoszulCohsChosenAcyclicConeProperty31 F) :=
  @actualKoszulCohsLiftedAcyclic_strictCone_iff31 k I _ F

#print axioms actualKoszulCohsFirstAcyclicRawConeTest31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
