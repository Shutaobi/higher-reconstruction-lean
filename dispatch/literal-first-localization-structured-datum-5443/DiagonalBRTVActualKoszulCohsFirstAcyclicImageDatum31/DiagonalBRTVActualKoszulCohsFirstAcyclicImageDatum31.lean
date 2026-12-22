import HigherReconstruction.DiagonalBRTVTableHomLiftClosedZeroConeImageDatum31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsLiftedAcyclicStrictConeIff31

/-! The actual native inputs are a strict closed-zero presentation and
the already checked native raw cone iff, not any equality involving
a hypothetical localization or a concrete double categorical map. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open CategoryTheory FormalDiagonalHessian BoundedCoh PointRecovery.Morita
open DiagonalEnriched (Acyclic)
open TableHomLift31 (StrictClosedZeroConeImageDatum31)
universe u
variable {k I : Type u} [Field k]

def actualKoszulCohsFirstAcyclicImageDatum31 (F : P k I) :
    StrictClosedZeroConeImageDatum31 (actualKoszulFiniteProjectiveObj31 F)
      (actualKoszulFiniteProjectiveCohsTable31 F) (fun A => Acyclic A.val.base.cochain) where
  label := id
  z := fun {_ _} g => actualCohsFoldSourceStrictCycle31 g
  unitZ := fun _ => rfl
  compZ := fun {_ _ _} f g => actualKoszulCohsSourceStrictCycle_comp31 f g
  W := actualKoszulCohsChosenAcyclicConeProperty31 F
  test := fun {A B} g => actualKoszulCohsLiftedAcyclic_strictCone_iff31 (A:=A) (B:=B) g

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
