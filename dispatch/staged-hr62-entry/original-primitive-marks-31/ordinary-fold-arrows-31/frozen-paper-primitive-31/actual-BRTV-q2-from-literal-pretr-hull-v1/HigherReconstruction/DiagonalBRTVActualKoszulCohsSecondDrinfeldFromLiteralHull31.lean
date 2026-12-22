import HigherReconstruction.DiagonalBRTVDrinfeldHullLocalizationTransport31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsSecondHullPerfectDenom31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsSecondRepresentedPerfectDenom31

/-! The named theorem is at the literal one-sided pretr hull,
on its actual Verdier class. Descend to the very same ordinary
Q₂ ingress using the singleton inclusion square; h₂ is the
output, not an input. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian BoundedCoh KoszulBounded31 PointRecovery.Morita
open DiagonalClasses (exacts)
universe u
variable {k I R : Type u} [Field k] [Fintype I] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F)
variable (Q₁ : ActualKoszulCohsFirstDrinfeldLiftModel31 F) (a : Affine F)
variable (h₁ : (actualKoszulCohsFirstDrinfeldLiftIngressHZero31 Q₁).IsLocalization
  (actualKoszulCohsHZeroQuasi31 F))
variable {CH DH : Type*} [Category CH] [Category DH]
variable (i₁ : Table.OriginalHZeroObj31 Q₁.dg ⥤ CH)
variable (cone : CategoryTheory.Arrow CH → CH)

include a h₁ in
theorem actualKoszulCohsSecondHullDenom_pullback_eq_represented31
    [i₁.Full] [i₁.Faithful]
    (display : ActualKoszulCohsDrinfeldHullConeDisplays31 Q₁ i₁ cone) :
    (drinfeldHullConeDenom31 i₁ (actualKoszulCohsPerfectHZeroLabel31 s Q₁) cone).inverseImage i₁ =
      actualKoszulCohsSecondDrinfeldRepresentedPerfect31 s Q₁ := by
  apply MorphismProperty.ext
  intro A B x
  rcases A with ⟨A⟩
  rcases B with ⟨B⟩
  let f : Q₁.dg.Hom A B 0 := x
  change drinfeldHullConeDenom31 i₁ (actualKoszulCohsPerfectHZeroLabel31 s Q₁) cone (i₁.map x) ↔
    ∃ Z : actualKoszulFiniteProjectiveObj31 F,
      Q₁.dg.ConeOverClass31 f Z ∧ nativeKoszulPerfectProjectiveLabel31 s Z
  constructor
  · intro hx
    obtain ⟨c,ec⟩ := (exacts (Q₁.dg.hom A B) 0).mkQ_surjective f
    obtain ⟨Z,hZ⟩ := actualKoszulCohsFirstDrinfeldLiftCones31 Q₁ a h₁ A B c
    have hc : Q₁.dg.ConeOverClass31 (Table.degreeZero c) Z :=
      (Table.coneOverClass31_hasCone c Z).mpr hZ
    have e : Table.degreeZero c = f := ec
    have hC : Q₁.dg.ConeOverClass31 f Z :=
      Eq.mp (congrArg (fun z : Q₁.dg.Hom A B 0 => Q₁.dg.ConeOverClass31 z Z) e) hc
    exact ⟨Z,hC,(actualKoszulCohsSecondHullDenom_iff_perfectCone31 s Q₁ a h₁ i₁ cone display f hC).mp hx⟩
  · rintro ⟨Z,hZ,hp⟩
    exact (actualKoszulCohsSecondHullDenom_iff_perfectCone31 s Q₁ a h₁ i₁ cone display f hZ).mpr hp

variable (Q₂ : ActualKoszulCohsSecondDrinfeldLiftModel31 s Q₁)
variable (i₂ : Table.OriginalHZeroObj31 Q₂.dg ⥤ DH)

theorem actualKoszulCohsSecondDrinfeldHZeroLocalization_from_literalHull31
    [i₁.IsEquivalence] [i₂.Full] [i₂.Faithful]
    (display : ActualKoszulCohsDrinfeldHullConeDisplays31 Q₁ i₁ cone)
    (cIso : ∀ {f g : CategoryTheory.Arrow CH}, (f ≅ g) → Nonempty (cone f ≅ cone g))
    (Φ : (drinfeldHullConeDenom31 i₁ (actualKoszulCohsPerfectHZeroLabel31 s Q₁) cone).Localization ≌ DH)
    (sq : (i₁ ⋙ (drinfeldHullConeDenom31 i₁ (actualKoszulCohsPerfectHZeroLabel31 s Q₁) cone).Q) ⋙ Φ.functor ≅
      actualKoszulCohsSecondDrinfeldHZeroIngress31 s Q₁ Q₂ ⋙ i₂) :
    (actualKoszulCohsSecondDrinfeldHZeroIngress31 s Q₁ Q₂).IsLocalization
      (actualKoszulCohsSecondDrinfeldNativeW31 s Q₁ a h₁) := by
  let W := drinfeldHullConeDenom31 i₁ (actualKoszulCohsPerfectHZeroLabel31 s Q₁) cone
  let J := actualKoszulCohsSecondDrinfeldHZeroIngress31 s Q₁ Q₂
  letI : W.RespectsIso := drinfeldHullConeDenom_respectsIso31 i₁
    (actualKoszulCohsPerfectHZeroLabel31 s Q₁) cone cIso
  have hJ : J.IsLocalization (W.inverseImage i₁) :=
    originalLocalization_of_drinfeldHull31 i₁.asEquivalence W Φ J i₂ sq
  have eqW : W.inverseImage i₁ = actualKoszulCohsSecondDrinfeldNativeW31 s Q₁ a h₁ :=
    (actualKoszulCohsSecondHullDenom_pullback_eq_represented31 s Q₁ a h₁ i₁ cone display).trans
      (actualKoszulCohsSecondDrinfeldNativeW_eq_representedPerfect31 s Q₁ a h₁).symm
  exact Eq.mp (congrArg (fun V => J.IsLocalization V) eqW) hJ

#print axioms actualKoszulCohsSecondHullDenom_pullback_eq_represented31
#print axioms actualKoszulCohsSecondDrinfeldHZeroLocalization_from_literalHull31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
