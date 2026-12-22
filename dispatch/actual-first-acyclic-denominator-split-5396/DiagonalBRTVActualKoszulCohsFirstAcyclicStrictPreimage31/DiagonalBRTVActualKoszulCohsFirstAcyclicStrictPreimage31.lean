import HigherReconstruction.DiagonalBRTVDrinfeld34RepresentedConeIso31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsLiftedAcyclicStrictConeIff31

/-! Apply the strict-arrow test literally to the composite of the
original class projection and the original universe-lift functor. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open CategoryTheory FormalDiagonalHessian BoundedCoh PointRecovery.Morita
open DiagonalEnriched (Acyclic)
open TableHomLift31 (liftTable liftTableHZeroUp31)
universe u
variable {k I : Type u} [Field k]

theorem actualKoszulCohsFirstRepresentedAcyclic_strictPreimage31 (F : P k I) :
    ((Table.drinfeld34RepresentedConeFamily31 (liftTable (actualKoszulFiniteProjectiveCohsTable31 F))
      (fun A => Acyclic A.val.base.cochain)).inverseImage
      (liftTableHZeroUp31 (actualKoszulFiniteProjectiveCohsTable31 F))).inverseImage
      (actualKoszulCohsStrictToHZero31 F) = actualKoszulCohsChosenAcyclicConeProperty31 F := by
  apply MorphismProperty.ext
  intro A B g
  exact actualKoszulCohsLiftedAcyclic_strictCone_iff31 (A:=A) (B:=B) g

#print axioms actualKoszulCohsFirstRepresentedAcyclic_strictPreimage31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
