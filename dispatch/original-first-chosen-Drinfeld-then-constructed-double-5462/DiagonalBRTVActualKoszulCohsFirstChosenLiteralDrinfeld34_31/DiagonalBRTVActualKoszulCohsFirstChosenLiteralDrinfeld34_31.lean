import HigherReconstruction.DiagonalBRTVActualKoszulCohsFirstLiftedAcyclicDenomExact31
import HigherReconstruction.DiagonalBRTVDrinfeldWordCoreActualLiteralCarrier31
import HigherReconstruction.DiagonalBRTVOriginalInheritedSecondLocalization31
import HigherReconstruction.DiagonalBRTVTableHomLiftEquivalence31

/-! Apply Drinfeld's cited H⁰ theorem to the actual chosen first quotient
and its actual lifted acyclic full subcategory. Then descend along the
same explicit Hom lift, not a selected ordinary-category model. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open CategoryTheory FormalDiagonalHessian BoundedCoh PointRecovery.Morita
open DiagonalEnriched (Acyclic)
open TableHomLift31 (liftTable liftTableHZeroEquivalence31)
universe u
variable {k I : Type u} [Field k] [Fintype I] {F : P k I}


def actualKoszulCohsFirstChosenLiteral31 (Q₁ : ActualKoszulCohsFirstDrinfeldLiftModel31 F) :
    ActualKoszulCohsFirstDrinfeldLiftModel31 F :=
  Q₁.wordCoreModel31

theorem actualKoszulCohsFirstChosenLiteral_isLocalization_of_Drinfeld34_31
    (Q₁ : ActualKoszulCohsFirstDrinfeldLiftModel31 F)
    (hNamed : Table.Drinfeld34PublishedLiteralPretriangulated31 k) :
    (actualKoszulCohsFirstDrinfeldLiftIngressHZero31 (actualKoszulCohsFirstChosenLiteral31 Q₁)).IsLocalization
      (actualKoszulCohsHZeroQuasi31 F) := by
  let Q := actualKoszulCohsFirstChosenLiteral31 Q₁
  let L := actualKoszulFiniteProjectiveCohsTable31 F
  let B : actualKoszulFiniteProjectiveObj31 F → Prop := fun A => Acyclic A.val.base.cochain
  let V := Table.drinfeld34RepresentedConeFamily31 (liftTable L) B
  let J := Table.drinfeld34LiteralHZeroIngress31 Q
  let E := liftTableHZeroEquivalence31 L
  letI : V.RespectsIso := Table.drinfeld34RepresentedCone_respectsIso31 _ _
  letI : J.IsLocalization V := hNamed _ B Q Q₁.wordCoreActualLiteralCarrier31
    (actualKoszulCohsFirstDrinfeldLiftAmbientPre31 F)
    (actualKoszulCohsFirstDrinfeldLiftAcyclicPre31 F)
  have h := originalLocalization_precompEquiv_inverseImage31 E V J
  change (actualKoszulCohsFirstDrinfeldLiftIngressHZero31 Q).IsLocalization (V.inverseImage E.functor) at h
  exact Eq.mp (congrArg (fun W => (actualKoszulCohsFirstDrinfeldLiftIngressHZero31 Q).IsLocalization W)
    (actualKoszulCohsFirstRepresentedAcyclic_pullback31 F)) h

#print axioms actualKoszulCohsFirstChosenLiteral31
#print axioms actualKoszulCohsFirstChosenLiteral_isLocalization_of_Drinfeld34_31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
