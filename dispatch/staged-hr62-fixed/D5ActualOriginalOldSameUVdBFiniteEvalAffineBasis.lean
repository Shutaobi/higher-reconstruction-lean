import D5ActualOriginalChosenMeetRetractsStacksInput
import D5ActualOriginalStacksAffineBasis
import D5ActualFunctionalFiniteEvaluationSurjOfPointwiseFrames

/-! Apply the real finite evaluation to any actual Spec-open basis
window of the same T₀. The span is of the one specified finite
family of true functionals, not of arbitrary substitute frames. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue HROriginalKMIndependentOldRawAtlas HROriginalKMRawWholeDenseAgreement
open scoped BigOperators
universe u
variable (K : Type u) [Field K] [CharZero K] (U : (independentOldRawScheme K).Modules)
variable {r : ℕ}
local notation "T₀" => nativeD5OriginalChosenBundleOnLiteralSix K U

theorem nativeD5OriginalOldSameUVdBFiniteEval_sectionSurj_on_affineBasis
    (p : Fin r → (T₀ ⟶ nativeStructureModule (literalSixChartScheme K)))
    (localRetracts : ∀ x : independentOldRawScheme K,
      ∃ (V : (independentOldRawScheme K).Opens) (_ : x ∈ V) (n : ℕ),
        Nonempty (NativeActualMeetFiniteStructureRetract U V (Fin n)))
    (W : (literalSixChartScheme K).Opens) (affine : W ∈ nativeD5OriginalStacksAffineBasis K)
    (span : ∀ l : chartSections W T₀ →ₗ[chartRing W] chartRing W,
      ∃ a : Fin r → chartRing W, ∀ x : chartSections W T₀,
        l x = ∑ i, a i * nativeActualFunctionalAt W (p i) x) :
    Function.Surjective
      (fun x : chartSections W (nativeActualFunctionalFiniteSource T₀ r) =>
        (nativeActualFunctionalFiniteEvaluation p).val.app (op W) x) := by
  have hP : Nonempty (NativeActualSpecOpenPresentation W) := affine
  obtain ⟨P⟩ := hP
  letI : IsOpenImmersion P.incl := P.isOpen
  have eqW : P.incl.opensRange = W := by
    apply TopologicalSpace.Opens.ext
    change Set.range P.incl.base = W.carrier
    exact P.range
  let pt := nativeD5OriginalChosenPointwise_of_oldMeetRetracts K U localRetracts
  let G (V : (literalSixChartScheme K).Opens) : Prop :=
    ∀ l : chartSections V T₀ →ₗ[chartRing V] chartRing V,
      ∃ a : Fin r → chartRing V, ∀ x : chartSections V T₀,
        l x = ∑ i, a i * nativeActualFunctionalAt V (p i) x
  let S (V : (literalSixChartScheme K).Opens) : Prop :=
    Function.Surjective (fun z : chartSections V (nativeActualFunctionalFiniteSource T₀ r) =>
      (nativeActualFunctionalFiniteEvaluation p).val.app (op V) z)
  have gen : G P.incl.opensRange := (congrArg G eqW).mpr span
  have surj : S P.incl.opensRange :=
    nativeActualFunctionalFiniteEvaluation_sectionSurj_of_pointwiseFrames (j := P.incl) p
      (pt.onSubopen (show P.incl.opensRange ≤ (⊤ : (literalSixChartScheme K).Opens) from le_top)) gen
  exact (congrArg S eqW).mp surj

#print axioms nativeD5OriginalOldSameUVdBFiniteEval_sectionSurj_on_affineBasis
end HigherReconstruction.D5ActualAffine
end
