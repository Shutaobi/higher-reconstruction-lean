import D5ActualNamedOldClosureCanonicalChosenUnit
import D5ActualFunctionalFiniteEvalSpecWindow
import D5ActualOriginalCechCochainLiftsOnWindows

/-! Same original old U, its literal T₀, and the same finite evaluation
on the actual degree-one pair windows of the ordered cover. The
Spec-window hypotheses identify precisely these windows; a cover by
smaller opens alone does not imply this section-surjectivity result. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue HROriginalKMIndependentOldRawAtlas HROriginalKMRawWholeDenseAgreement
universe u

variable (K : Type u) [Field K] [CharZero K] (U : (independentOldRawScheme K).Modules)
variable {r : ℕ}
local notation "T₀" => NativeD5NamedOldGraphInput.nativeChosenBundle
  (nativeD5IndependentOldActualGraphInput K) U

theorem nativeD5OriginalOldSameUVdBFiniteEval_cochainOne_surjective
    (p : Fin r → (T₀ ⟶ nativeStructureModule (literalSixChartScheme K)))
    (windows : ∀ s : Intersection 6 1, ∃ D : NativeActualFunctionalFiniteEvalSpecWindow p,
      D.opens = nativeD5OriginalCechWindow K ⊤ s.val) :
    Function.Surjective
      (fun c : NativeD5OriginalCechSectionSlots K (nativeActualFunctionalFiniteSource T₀ r) ⊤ 1 =>
        nativeD5OriginalCechCochainsOnMorphism K (nativeActualFunctionalFiniteEvaluation p) ⊤ 1 c) := by
  apply nativeD5OriginalCechCochainsOnMorphism_surjective_of_windowSections K
    (nativeActualFunctionalFiniteEvaluation p) ⊤ 1
  intro s
  obtain ⟨D, hD⟩ := windows s
  let S (W : (literalSixChartScheme K).Opens) : Prop :=
    Function.Surjective
      (fun x : chartSections W (nativeActualFunctionalFiniteSource T₀ r) =>
        (nativeActualFunctionalFiniteEvaluation p).val.app (op W) x)
  exact (congrArg S hD).mp D.sectionSurj

#print axioms nativeD5OriginalOldSameUVdBFiniteEval_cochainOne_surjective
end HigherReconstruction.D5ActualAffine
end
