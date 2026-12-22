import HigherReconstruction.DiagonalBRTVDrinfeld34LiteralPrecompDatum31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsFirstLiftedAcyclicDenomExact31
import HigherReconstruction.DiagonalBRTVDrinfeldWordCoreActualLiteralCarrier31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsFirstDrinfeldLiftPre31
import HigherReconstruction.DiagonalBRTVTableHomLiftEquivalence31

/-! Exact native operands for the named first Drinfeld result. The
core is the checked literal word core on the same native labels,
and the chosen H⁰ ingress is definitionally the same composite. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open CategoryTheory FormalDiagonalHessian BoundedCoh PointRecovery.Morita
open TableHomLift31 (liftTableHZeroEquivalence31)
universe u
variable {k I : Type u} [Field k] [Fintype I] {F : P k I}

def actualKoszulCohsFirstChosenLiteral31 (Q₁ : ActualKoszulCohsFirstDrinfeldLiftModel31 F) :
    ActualKoszulCohsFirstDrinfeldLiftModel31 F :=
  Q₁.wordCoreModel31

omit [Fintype I] in
theorem actualKoszulCohsFirstChosenLiteralPrecomp_ingress31
    (Q₁ : ActualKoszulCohsFirstDrinfeldLiftModel31 F) :
    (liftTableHZeroEquivalence31 (actualKoszulFiniteProjectiveCohsTable31 F)).functor ⋙
      Table.drinfeld34LiteralHZeroIngress31 (actualKoszulCohsFirstChosenLiteral31 Q₁) =
      actualKoszulCohsFirstDrinfeldLiftIngressHZero31 (actualKoszulCohsFirstChosenLiteral31 Q₁) :=
  rfl

def actualKoszulCohsFirstChosenLiteralPrecompInputs31 (Q₁ : ActualKoszulCohsFirstDrinfeldLiftModel31 F) :
    Table.Drinfeld34LiteralPrecompDatum31
      (actualKoszulCohsFirstChosenLiteral31 Q₁)
      (actualKoszulCohsFirstDrinfeldLiftIngressHZero31 (actualKoszulCohsFirstChosenLiteral31 Q₁))
      (actualKoszulCohsHZeroQuasi31 F) :=
  ⟨liftTableHZeroEquivalence31 (actualKoszulFiniteProjectiveCohsTable31 F),
    actualKoszulCohsFirstChosenLiteralPrecomp_ingress31 Q₁,
    actualKoszulCohsFirstRepresentedAcyclic_pullback31 F,
    Q₁.wordCoreActualLiteralCarrier31,
    actualKoszulCohsFirstDrinfeldLiftAmbientPre31 F,
    actualKoszulCohsFirstDrinfeldLiftAcyclicPre31 F⟩

#print axioms actualKoszulCohsFirstChosenLiteral31
#print axioms actualKoszulCohsFirstChosenLiteralPrecomp_ingress31
#print axioms actualKoszulCohsFirstChosenLiteralPrecompInputs31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
