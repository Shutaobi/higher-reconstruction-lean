import HigherReconstruction.DiagonalBRTVActualKoszulCohsSecondNativeWRepresentedCone31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsFirstDrinfeldLiftQuotientPre31

/-! Drinfeld's second Verdier denominator is the same native W₂:
there exists an actual represented cone in the original perfect
full subcategory. Supply both directions on the exact H⁰ class. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian BoundedCoh KoszulBounded31 PointRecovery.Morita
open DiagonalClasses (exacts)
universe u
variable {k I R : Type u} [Field k] [Fintype I] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F)
variable (Q₁ : ActualKoszulCohsFirstDrinfeldLiftModel31 F)

def actualKoszulCohsSecondDrinfeldRepresentedPerfect31 :
    MorphismProperty (Table.OriginalHZeroObj31 Q₁.dg) :=
  fun A B f => ∃ Z : actualKoszulFiniteProjectiveObj31 F,
    Q₁.dg.ConeOverClass31 (show Q₁.dg.Hom A.val B.val 0 from f) Z ∧
      nativeKoszulPerfectProjectiveLabel31 s Z

variable (a : Affine F)
variable (h₁ : (actualKoszulCohsFirstDrinfeldLiftIngressHZero31 Q₁).IsLocalization
  (actualKoszulCohsHZeroQuasi31 F))

theorem actualKoszulCohsSecondDrinfeldNativeW_eq_representedPerfect31 :
    actualKoszulCohsSecondDrinfeldNativeW31 s Q₁ a h₁ =
      actualKoszulCohsSecondDrinfeldRepresentedPerfect31 s Q₁ := by
  apply MorphismProperty.ext
  intro A B f
  rcases A with ⟨A⟩
  rcases B with ⟨B⟩
  change (actualKoszulCohsSecondDrinfeldNativeW31 s Q₁ a h₁) f ↔
    ∃ Z : actualKoszulFiniteProjectiveObj31 F,
      Q₁.dg.ConeOverClass31 (show Q₁.dg.Hom A B 0 from f) Z ∧ nativeKoszulPerfectProjectiveLabel31 s Z
  constructor
  · intro hf
    obtain ⟨g,eg⟩ := (exacts (Q₁.dg.hom A B) 0).mkQ_surjective
      (show Q₁.dg.Hom A B 0 from f)
    obtain ⟨Z,hZ⟩ := actualKoszulCohsFirstDrinfeldLiftCones31 Q₁ a h₁ A B g
    have hc₀ : Q₁.dg.ConeOverClass31 (Table.degreeZero g) Z :=
      (Table.coneOverClass31_hasCone g Z).mpr hZ
    have eh : Table.degreeZero g = (show Q₁.dg.Hom A B 0 from f) := eg
    have hc : Q₁.dg.ConeOverClass31 (show Q₁.dg.Hom A B 0 from f) Z := eh ▸ hc₀
    exact ⟨Z,hc,(actualKoszulCohsSecondDrinfeldNativeW_iff_conePerfect31 s Q₁ a h₁ f hc).mp hf⟩
  · rintro ⟨Z,hZ,hp⟩
    exact (actualKoszulCohsSecondDrinfeldNativeW_iff_conePerfect31 s Q₁ a h₁ f hZ).mpr hp

#print axioms actualKoszulCohsSecondDrinfeldRepresentedPerfect31
#print axioms actualKoszulCohsSecondDrinfeldNativeW_eq_representedPerfect31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
