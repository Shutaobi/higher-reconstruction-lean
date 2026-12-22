import D5ActualModuleEpiOfActualSpecCoverSections
import D5ActualOriginalOldSameUSourceBundleAffineQC
import D5ActualFunctionalFiniteSourceAffineQCV2
import D5ActualFunctionalFiniteEvaluationSurjOfPointwiseFrames
import D5ActualOriginalFirstOrderedAtlas

/-! The actual finite evaluation on the originally transported U is
epi as soon as the one finite family of actual old functionals spans
on the six singleton charts. This is a sheaf epi, not a sectionwise
surjectivity assertion on every open. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue HROriginalKMIndependentOldRawAtlas HROriginalKMSixChartSurfaceRingDiagram
open scoped BigOperators
universe u
variable (K : Type u) [Field K] [CharZero K] (U : (independentOldRawScheme K).Modules)
variable {r : ℕ}
local notation "T₀" => nativeD5OriginalChosenBundleOnLiteralSix K U

theorem nativeD5OriginalOldSameUVdBFiniteEval_epi_of_singletons
    (p : Fin r → (nativeD5OriginalChosenBundleOnLiteralSix K U ⟶
      nativeStructureModule (literalSixChartScheme K)))
    (localRetracts : ∀ x : independentOldRawScheme K,
      ∃ (V : (independentOldRawScheme K).Opens) (_ : x ∈ V) (n : ℕ),
        Nonempty (NativeActualMeetFiniteStructureRetract U V (Fin n)))
    (spans : ∀ i : Fin 6,
      let W := nativeD5OriginalSixOrderedAtlas K i
      ∀ l : chartSections W T₀ →ₗ[chartRing W] chartRing W,
        ∃ a : Fin r → chartRing W, ∀ x : chartSections W T₀,
          l x = ∑ j, a j * nativeActualFunctionalAt W (p j) x) :
    Epi (nativeActualFunctionalFiniteEvaluation p) := by
  let X := literalSixChartScheme K
  let A (i : Fin 6) : CommRingCat.{u} := originalSixChartRing K (nativeD5SixChartIndex i)
  let κ (i : Fin 6) : Spec (A i) ⟶ X := originalSixChartOpen K (nativeD5SixChartIndex i)
  letI (i : Fin 6) : IsOpenImmersion (κ i) :=
    nativeD5OriginalSixChartOpen K (nativeD5SixChartIndex i)
  let B := nativeActualFunctionalFiniteSource T₀ r
  let E := nativeActualMeetEndModuleSheaf T₀
  let Φ : B ⟶ E := nativeActualFunctionalFiniteEvaluation p
  have cover : (⨆ i : Fin 6, (κ i).opensRange) = ⊤ :=
    nativeD5OriginalSixOrderedAtlas_cover K
  have hB : nativeActualAffineQC X B := nativeActualFunctionalFiniteSource_affineQC (r := r)
    (nativeD5OriginalOldSameU_affineQC_of_oldMeetRetracts K U localRetracts)
  have hE : nativeActualAffineQC X E :=
    nativeD5OriginalChosenEndAffineQC_of_oldMeetRetracts K U localRetracts
  let pt := nativeD5OriginalChosenPointwise_of_oldMeetRetracts K U localRetracts
  apply nativeActualModule_epi_of_actualSpecCover_sections Φ κ cover hB hE
  intro i
  exact nativeActualFunctionalFiniteEvaluation_sectionSurj_of_pointwiseFrames (j := κ i) p
    (pt.onSubopen (show (κ i).opensRange ≤ (⊤ : X.Opens) from le_top)) (spans i)

#print axioms nativeD5OriginalOldSameUVdBFiniteEval_epi_of_singletons
end HigherReconstruction.D5ActualAffine
end
