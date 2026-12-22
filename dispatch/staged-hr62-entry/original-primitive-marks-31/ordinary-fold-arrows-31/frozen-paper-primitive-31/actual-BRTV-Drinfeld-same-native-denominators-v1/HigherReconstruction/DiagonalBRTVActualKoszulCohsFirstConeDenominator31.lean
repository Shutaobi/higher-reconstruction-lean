import HigherReconstruction.DiagonalBRTVActualKoszulCohsHZeroDerivedMaps31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsProjectiveConeShift31

/-! The actual denominator family of the first H⁰ localization
is exactly the image of the arrows whose *actual native represented
cone* has acyclic underlying complex. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open CategoryTheory FormalDiagonalHessian BoundedCoh PointRecovery.Morita
open DiagonalEnriched (Acyclic)
universe u
variable {k I : Type u} [Field k]

def actualKoszulCohsChosenAcyclicConeProperty31 (F : P k I) :
    MorphismProperty (actualKoszulFiniteProjectiveObj31 F) :=
  fun _ _ f => Acyclic (actualKoszulCohsProjectiveCone31 f).val.base.cochain

theorem actualKoszulCohsProjectiveQuasi_eq_chosenAcyclicCone31 (F : P k I) :
    actualKoszulCohsProjectiveQuasi31 F = actualKoszulCohsChosenAcyclicConeProperty31 F := by
  funext A B f
  exact propext (actualKoszulCohsProjectiveCone_acyclic_iff31 f).symm

theorem actualKoszulCohsHZeroQuasi_eq_chosenAcyclicCone31 (F : P k I) :
    actualKoszulCohsHZeroQuasi31 F =
      (actualKoszulCohsChosenAcyclicConeProperty31 F).map (actualKoszulCohsStrictToHZero31 F) :=
  congrArg (fun W : MorphismProperty (actualKoszulFiniteProjectiveObj31 F) =>
    W.map (actualKoszulCohsStrictToHZero31 F))
      (actualKoszulCohsProjectiveQuasi_eq_chosenAcyclicCone31 F)

#print axioms actualKoszulCohsProjectiveQuasi_eq_chosenAcyclicCone31
#print axioms actualKoszulCohsHZeroQuasi_eq_chosenAcyclicCone31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
