import D5ActualNamedOldClosureCanonicalChosenUnit
import D5ActualOriginalEndSheafAffineQC
import D5ActualOriginalCechStacksTupleAffine

/-! Native geometric prerequisites for applying the affine Čech
comparison to End of the same U over the literal old epsilon.
The local frame input is on U, not on a replacement bundle, and
there is no cohomology or acyclicity assumption. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue HROriginalKMIndependentOldRawAtlas
universe u
variable (K : Type u) [Field K] [CharZero K]

theorem nativeD5ActualOldChosenEndStacks_affineQC
    (U : (independentOldRawScheme K).Modules)
    (point : NativeActualTPointwiseSplit U (⊤ : (independentOldRawScheme K).Opens)) :
    nativeActualAffineQC (literalSixChartScheme K)
      (nativeActualMeetEndModuleSheaf
        ((nativeD5IndependentOldActualGraphInput K).nativeChosenBundle U)) :=
  nativeD5OriginalEndSheaf_affineQC K ((nativeD5IndependentOldActualGraphInput K).nativeChosenBundle U)
    ((nativeD5IndependentOldActualGraphInput K).nativeChosenBundle_pointwise U point)

theorem nativeD5ActualOldChosenEndStacks_cover_and_affine_tuples :
    (⨆ a, nativeD5OriginalSixOrderedAtlas K a) = ⊤ ∧
      ∀ (n : ℕ) (t : Fin (n + 1) → Fin 6),
        Nonempty (NativeActualSpecOpenPresentation (nativeD5OriginalCechTupleOpen K t)) :=
  ⟨nativeD5OriginalSixOrderedAtlas_cover K,
    fun _ t => ⟨nativeD5OriginalCechTupleSpecPresentation K t⟩⟩

#print axioms nativeD5ActualOldChosenEndStacks_affineQC
#print axioms nativeD5ActualOldChosenEndStacks_cover_and_affine_tuples
end HigherReconstruction.D5ActualAffine
end
