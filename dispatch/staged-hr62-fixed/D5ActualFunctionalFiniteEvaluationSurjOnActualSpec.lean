import D5ActualFunctionalFiniteEvaluationMorphism
import D5ActualFunctionalDualVectorsOnChartRetract
import D5ActualMeetFunctionalFiniteEvaluationSpec
import D5ActualPointwiseChartMeetEndLift

/-! On the actual affine Spec and with its actual T retract, the
span of the restricted genuine functionals gives surjectivity of
sections of the single finite evaluation morphism. This is local
to the chosen Spec and does not assert global surjectivity. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open scoped BigOperators

universe u
variable {X : Scheme.{u}} {T : X.Modules} {n : ℕ}
variable {A : CommRingCat.{u}} {j : Spec A ⟶ X} [IsOpenImmersion j]

theorem nativeActualFunctionalFiniteEvaluation_sectionSurj_onSpec
    (p : Fin n → (T ⟶ nativeStructureModule X)) {r : ℕ}
    (P : NativeActualChartFreeRetract T j.opensRange (Fin r))
    (gen : ∀ l : chartSections j.opensRange T →ₗ[chartRing j.opensRange] chartRing j.opensRange,
      ∃ a : Fin n → chartRing j.opensRange, ∀ x : chartSections j.opensRange T,
        l x = ∑ i, a i * nativeActualFunctionalAt j.opensRange (p i) x) :
    Function.Surjective
      (fun x : chartSections j.opensRange (nativeActualFunctionalFiniteSource T n) =>
        (nativeActualFunctionalFiniteEvaluation p).val.app (op j.opensRange) x) := by
  let W := j.opensRange
  have point : NativeActualTPointwiseSplit T W :=
    fun _ hx => ⟨W, le_rfl, hx, r, ⟨P⟩⟩
  let L := nativeActualPointwiseChartSectionLocalizations j T point
  obtain ⟨b, hb⟩ := nativeActualFunctional_dualVectors_of_chartRetract P le_rfl p gen
  intro y
  let g : End (nativeActualMeetCoefficientSheaf W T) := y
  obtain ⟨v, hv⟩ := nativeActualMeetFunctionalRankOne_finiteSurj_onSpec L p b hb g
  exact ⟨nativeActualFunctionalFiniteSourceSection W v,
    (nativeActualFunctionalFiniteEvaluation_sections p W v).trans hv⟩

#print axioms nativeActualFunctionalFiniteEvaluation_sectionSurj_onSpec
end HigherReconstruction.D5ActualAffine
end
