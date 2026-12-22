import HigherReconstruction.DiagonalBRTVActualKoszulCohsFirstLiftedAcyclicDenomExact31
import HigherReconstruction.DiagonalBRTVDrinfeldWordCoreActualLiteralCarrier31
import HigherReconstruction.DiagonalBRTVOriginalInheritedSecondLocalization31

/-! Apply Drinfeld's cited H⁰ theorem to the actual chosen first quotient
and its actual lifted acyclic full subcategory. Then descend along the
same explicit Hom lift, not a selected ordinary-category model. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open CategoryTheory FormalDiagonalHessian BoundedCoh PointRecovery.Morita
open DiagonalEnriched (Acyclic)
open TableHomLift31 (liftTable liftHZeroEquiv31 liftTableHZeroUp31 liftTableHZeroDown31 liftTableHZeroUpDown31)
universe u
variable {k I : Type u} [Field k] [Fintype I] {F : P k I}

private def actualKoszulCohsHomLiftHZeroEquiv31 (S : P k I) :
    Table.OriginalHZeroObj31 (actualKoszulFiniteProjectiveCohsTable31 S) ≌
      Table.OriginalHZeroObj31 (liftTable (actualKoszulFiniteProjectiveCohsTable31 S)) := by
  let L := actualKoszulFiniteProjectiveCohsTable31 S
  refine CategoryTheory.Equivalence.mk (liftTableHZeroUp31 L) (liftTableHZeroDown31 L)
    (liftTableHZeroUpDown31 L).symm ?_
  refine NatIso.ofComponents (fun A => Iso.refl A) ?_
  intro A B f
  let J := liftTableHZeroDown31 L ⋙ liftTableHZeroUp31 L
  have hr : J.map f ≫ 𝟙 (J.obj B) = J.map f := CategoryTheory.Category.comp_id _
  have hl : 𝟙 A ≫ f = f := CategoryTheory.Category.id_comp _
  have hm : J.map f = f := (liftHZeroEquiv31 L A.val B.val).apply_symm_apply f
  exact hr.trans (hm.trans hl.symm)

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
  let E := actualKoszulCohsHomLiftHZeroEquiv31 F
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
