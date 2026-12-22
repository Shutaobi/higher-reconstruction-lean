import HigherReconstruction.DiagonalBRTVDrinfeldSameWordHZero31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsSecondDrinfeldFromLiteralHull31

/-! Paste the genuine named literal comparison on P across a strict
same-word change to the actual Q₂. Neither side's localization is a
premise; the named comparison and actual perfect hull display remain. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian BoundedCoh KoszulBounded31 PointRecovery.Morita
universe u
variable {k I R : Type u} [Field k] [Fintype I] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F)
variable (Q₁ : ActualKoszulCohsFirstDrinfeldLiftModel31 F) (a : Affine F)
variable (h₁ : (actualKoszulCohsFirstDrinfeldLiftIngressHZero31 Q₁).IsLocalization
  (actualKoszulCohsHZeroQuasi31 F))
variable {CH DH : Type*} [CategoryTheory.Category CH] [CategoryTheory.Category DH]
variable (i₁ : Table.OriginalHZeroObj31 Q₁.dg ⥤ CH) [i₁.IsEquivalence]
variable (cone : CategoryTheory.Arrow CH → CH)
variable (Q₂ P₀ : ActualKoszulCohsSecondDrinfeldLiftModel31 s Q₁)
variable (iP : Table.OriginalHZeroObj31 P₀.dg ⥤ DH) [iP.Full] [iP.Faithful]

theorem actualKoszulCohsSecondDrinfeldHZeroLocalization_on_sameLiteralWord31
    (e : Table.ExactDrinfeldFreeModel31.StrictWordIso31 Q₂ P₀)
    (display : ActualKoszulCohsDrinfeldHullConeDisplays31 Q₁ i₁ cone)
    (cIso : ∀ {f g : CategoryTheory.Arrow CH}, (f ≅ g) → Nonempty (cone f ≅ cone g))
    (Φ : (drinfeldHullConeDenom31 i₁ (actualKoszulCohsPerfectHZeroLabel31 s Q₁) cone).Localization ≌ DH)
    (sqP : (i₁ ⋙ (drinfeldHullConeDenom31 i₁ (actualKoszulCohsPerfectHZeroLabel31 s Q₁) cone).Q) ⋙
      Φ.functor ≅ actualKoszulCohsSecondDrinfeldHZeroIngress31 s Q₁ P₀ ⋙ iP) :
    (actualKoszulCohsSecondDrinfeldHZeroIngress31 s Q₁ Q₂).IsLocalization
      (actualKoszulCohsSecondDrinfeldNativeW31 s Q₁ a h₁) := by
  let E := e.originalWordHZeroForward31
  letI : E.IsEquivalence := e.originalWordHZero_isEquivalence31
  let J := actualKoszulCohsSecondDrinfeldHZeroIngress31 s Q₁ Q₂
  let K := actualKoszulCohsSecondDrinfeldHZeroIngress31 s Q₁ P₀
  have j : J ⋙ E ≅ K := e.originalWordHZeroIngressSquare31
  have sq : (i₁ ⋙ (drinfeldHullConeDenom31 i₁ (actualKoszulCohsPerfectHZeroLabel31 s Q₁) cone).Q) ⋙
      Φ.functor ≅ J ⋙ (E ⋙ iP) :=
    sqP ≪≫ Functor.isoWhiskerRight j.symm iP ≪≫ Functor.associator J E iP
  exact actualKoszulCohsSecondDrinfeldHZeroLocalization_from_literalHull31
    s Q₁ a h₁ i₁ cone Q₂ (E ⋙ iP) display cIso Φ sq

#print axioms actualKoszulCohsSecondDrinfeldHZeroLocalization_on_sameLiteralWord31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
