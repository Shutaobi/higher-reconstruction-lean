import HigherReconstruction.DiagonalBRTVDrinfeld34RepresentedConeIso31
import HigherReconstruction.DiagonalBRTVTableHomLiftHZero31

/-! Name the actual represented acyclic family and its exact universe-lift
pullback separately. Iso-stability is read from the fixed represented
family, not assumed of the eventual first localization law. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open CategoryTheory FormalDiagonalHessian BoundedCoh PointRecovery.Morita
open DiagonalEnriched (Acyclic)
open TableHomLift31 (liftTable liftHZeroEquiv31 liftTableHZeroUp31)
universe u
variable {k I : Type u} [Field k]

def actualKoszulCohsFirstLiftedAcyclicFamily31 (F : P k I) :
    MorphismProperty (Table.OriginalHZeroObj31 (liftTable (actualKoszulFiniteProjectiveCohsTable31 F))) :=
  Table.drinfeld34RepresentedConeFamily31 (liftTable (actualKoszulFiniteProjectiveCohsTable31 F))
    (fun A => Acyclic A.val.base.cochain)

def actualKoszulCohsFirstAcyclicPullbackProperty31 (F : P k I) :
    MorphismProperty (Table.OriginalHZeroObj31 (actualKoszulFiniteProjectiveCohsTable31 F)) :=
  (actualKoszulCohsFirstLiftedAcyclicFamily31 F).inverseImage
    (liftTableHZeroUp31 (actualKoszulFiniteProjectiveCohsTable31 F))

theorem actualKoszulCohsFirstAcyclicPullback_respectsIso31 (F : P k I) :
    (actualKoszulCohsFirstAcyclicPullbackProperty31 F).RespectsIso := by
  let V := actualKoszulCohsFirstLiftedAcyclicFamily31 F
  letI : V.RespectsIso := Table.drinfeld34RepresentedCone_respectsIso31
    (liftTable (actualKoszulFiniteProjectiveCohsTable31 F)) (fun A => Acyclic A.val.base.cochain)
  exact MorphismProperty.RespectsIso.inverseImage V
    (liftTableHZeroUp31 (actualKoszulFiniteProjectiveCohsTable31 F))

#print axioms actualKoszulCohsFirstLiftedAcyclicFamily31
#print axioms actualKoszulCohsFirstAcyclicPullbackProperty31
#print axioms actualKoszulCohsFirstAcyclicPullback_respectsIso31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
