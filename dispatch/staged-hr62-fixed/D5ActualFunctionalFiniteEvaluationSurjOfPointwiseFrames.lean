import D5ActualFunctionalFiniteEvaluationMorphism
import D5ActualVdBFiniteProjectiveDualVectors
import D5ActualMeetFunctionalFiniteEvaluationSpec
import D5ActualChartPrincipalCoverFiniteProjective
import D5ActualPointwiseChartMeetEndLift

/-! On the actual Spec affine, pointwise frames suffice. The only
split chosen over the full affine is in its section module, via
finite projectivity. The actual sheaf End read uses the original
localizations independently of that algebraic split. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open scoped BigOperators

universe u
variable {X : Scheme.{u}} {T : X.Modules} {r : ℕ}
variable {A : CommRingCat.{u}} {j : Spec A ⟶ X} [IsOpenImmersion j]

theorem nativeActualFunctionalFiniteEvaluation_sectionSurj_of_pointwiseFrames
    (p : Fin r → (T ⟶ nativeStructureModule X))
    (pt : NativeActualTPointwiseSplit T j.opensRange)
    (gen : ∀ l : chartSections j.opensRange T →ₗ[chartRing j.opensRange] chartRing j.opensRange,
      ∃ a : Fin r → chartRing j.opensRange, ∀ x : chartSections j.opensRange T,
        l x = ∑ i, a i * nativeActualFunctionalAt j.opensRange (p i) x) :
    Function.Surjective
      (fun x : chartSections j.opensRange (nativeActualFunctionalFiniteSource T r) =>
        (nativeActualFunctionalFiniteEvaluation p).val.app (op j.opensRange) x) := by
  let W := j.opensRange
  letI : CommRing (chartRing W) :=
    show CommRing (X.presheaf.obj (op W) : Type u) from inferInstance
  have h := nativeActualChart_finiteProjective_of_pointwiseActualFrames j T pt
  letI : Module.Finite (chartRing W) (chartSections W T) := h.1
  letI : Module.Projective (chartRing W) (chartSections W T) := h.2
  let f (i : Fin r) : chartSections W T →ₗ[chartRing W] chartRing W :=
    nativeActualFunctionalAt W (p i)
  obtain ⟨b, hb⟩ := actualVdB_dualVectors_of_finiteProjective f gen
  let L := nativeActualPointwiseChartSectionLocalizations j T pt
  intro y
  let g : End (nativeActualMeetCoefficientSheaf W T) := y
  obtain ⟨v, hv⟩ := nativeActualMeetFunctionalRankOne_finiteSurj_onSpec L p b hb g
  exact ⟨nativeActualFunctionalFiniteSourceSection W v,
    (nativeActualFunctionalFiniteEvaluation_sections p W v).trans hv⟩

#print axioms nativeActualFunctionalFiniteEvaluation_sectionSurj_of_pointwiseFrames
end HigherReconstruction.D5ActualAffine
end
