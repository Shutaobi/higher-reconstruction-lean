import HigherReconstruction.DiagonalBRTVActualKoszulCohsFirstChosenLiteralPrecompInputs31

/-! The exact native first H⁰ quotient law follows by applying the
explicitly cited Drinfeld theorem to the actual constructed literal
word core, with the already proved native denominator equality. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open CategoryTheory FormalDiagonalHessian BoundedCoh PointRecovery.Morita
universe u
variable {k I : Type u} [Field k] [Fintype I] {F : P k I}

omit [Fintype I] in
theorem actualKoszulCohsFirstChosenLiteral_isLocalization_of_Drinfeld34_31
    (Q₁ : ActualKoszulCohsFirstDrinfeldLiftModel31 F)
    (hNamed : Table.Drinfeld34PublishedLiteralPretriangulated31 k) :
    (actualKoszulCohsFirstDrinfeldLiftIngressHZero31 (actualKoszulCohsFirstChosenLiteral31 Q₁)).IsLocalization
      (actualKoszulCohsHZeroQuasi31 F) :=
  Table.Drinfeld34LiteralPrecompDatum31.isLocalization31
    (actualKoszulCohsFirstChosenLiteralPrecompInputs31 Q₁) hNamed

#print axioms actualKoszulCohsFirstChosenLiteral31
#print axioms actualKoszulCohsFirstChosenLiteral_isLocalization_of_Drinfeld34_31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
