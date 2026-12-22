import HigherReconstruction.DiagonalBRTVDrinfeld34PublishedLiteralPretriangulated31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsSecondChosenLiteralCarrier31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsSecondPerfectFullPre31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsSecondRepresentedPerfectDenom31

/-! Apply the exact named result, rather than an arbitrary hull diagram,
to the actually constructed literal second quotient. This is not a
localization claim for an arbitrary larger ambient second model. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian BoundedCoh KoszulBounded31 PointRecovery.Morita
universe u
variable {k I R : Type u} [Field k] [Fintype I] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F)
variable (Q₁ : ActualKoszulCohsFirstDrinfeldLiftModel31 F) (a : Affine F)
variable (h₁ : (actualKoszulCohsFirstDrinfeldLiftIngressHZero31 Q₁).IsLocalization
  (actualKoszulCohsHZeroQuasi31 F))
variable (Q₂ : ActualKoszulCohsSecondDrinfeldLiftModel31 s Q₁)

theorem actualKoszulCohsSecondChosenLiteral_isLocalization_of_Drinfeld34_31
    (hNamed : Table.Drinfeld34PublishedLiteralPretriangulated31 k)
    (hMap : NativeBoundedProjectiveQAcHomOnto31 R) :
    (actualKoszulCohsSecondDrinfeldHZeroIngress31 s Q₁
      (actualKoszulCohsSecondChosenLiteral31 s Q₁ Q₂)).IsLocalization
        (actualKoszulCohsSecondDrinfeldNativeW31 s Q₁ a h₁) := by
  let Q := actualKoszulCohsSecondChosenLiteral31 s Q₁ Q₂
  let J := actualKoszulCohsSecondDrinfeldHZeroIngress31 s Q₁ Q
  have hJ : J.IsLocalization (actualKoszulCohsSecondDrinfeldRepresentedPerfect31 s Q₁) :=
    hNamed Q₁.dg (nativeKoszulPerfectProjectiveLabel31 s) Q
      (actualKoszulCohsSecondChosenLiteralCarrier31 s Q₁ Q₂)
      (actualKoszulCohsFirstDrinfeldLiftPretriangulated31 Q₁ a h₁)
      (actualKoszulCohsSecondPerfectFullPre_of_ProjectiveHomOnto31 s Q₁ a h₁ hMap)
  exact Eq.mp (congrArg (fun W => J.IsLocalization W)
    (actualKoszulCohsSecondDrinfeldNativeW_eq_representedPerfect31 s Q₁ a h₁).symm) hJ

#print axioms actualKoszulCohsSecondChosenLiteral_isLocalization_of_Drinfeld34_31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
