import HigherReconstruction.DiagonalBRTVActualKoszulCohsFirstAcyclicRawConeTest31

/-! Instantiate the identity-label datum using the already proved whole
native test function. The two reads are exact equalities of the full
canonical functor and the full original strict property. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open CategoryTheory FormalDiagonalHessian BoundedCoh PointRecovery.Morita
open DiagonalEnriched (Acyclic)
open TableHomLift31 (StrictClosedZeroConeImageDatum31 strictClosedZeroConeImageDatumId31)
universe u
variable {k I : Type u} [Field k]

def actualKoszulCohsFirstAcyclicImageDatum31 (F : P k I) :
    StrictClosedZeroConeImageDatum31 (actualKoszulFiniteProjectiveObj31 F)
      (actualKoszulFiniteProjectiveCohsTable31 F) (fun A => Acyclic A.val.base.cochain) :=
  strictClosedZeroConeImageDatumId31
    (actualKoszulFiniteProjectiveCohsTable31 F) (fun A => Acyclic A.val.base.cochain)
    (fun {_ _} g => actualCohsFoldSourceStrictCycle31 g) (fun _ => rfl)
    (fun {_ _ _} f g => actualKoszulCohsSourceStrictCycle_comp31 f g)
    (actualKoszulCohsChosenAcyclicConeProperty31 F) (actualKoszulCohsFirstAcyclicRawConeTest31 F)

theorem actualKoszulCohsFirstAcyclicImageDatum_projection31 (F : P k I) :
    (actualKoszulCohsFirstAcyclicImageDatum31 F).projection31 = actualKoszulCohsStrictToHZero31 F :=
  rfl

theorem actualKoszulCohsFirstAcyclicImageDatum_property31 (F : P k I) :
    (actualKoszulCohsFirstAcyclicImageDatum31 F).W = actualKoszulCohsChosenAcyclicConeProperty31 F :=
  rfl

#print axioms actualKoszulCohsFirstAcyclicImageDatum31
#print axioms actualKoszulCohsFirstAcyclicImageDatum_projection31
#print axioms actualKoszulCohsFirstAcyclicImageDatum_property31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
