import D5ActualAugmentedCechOriginalTilting
import D5ActualOriginalInitialSixCechOverlap
import D5ActualOriginalSixSpecChartScalars
import D5ActualCechSameCoverGlobalHZero
import D5ActualContractionGammaHomNaturality

/-! The original actual augmented row follows from tilting of the
image of this very sheaf and the published Čech/derived-Ext
comparison on this very affine cover. The cover, zero overlaps
and localization maps are provided by the actual old six charts. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HigherReconstruction.D5Contact.Formal.Geometry.Generation
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue HROriginalKMOriginalCartanBase
universe u
variable (K : Type u) [Field K] [CharZero K]

theorem nativeD5OriginalSixAugmented_fromSameTilting
    (T : (literalSixChartScheme K).Modules)
    (point : ∀ a, NativeActualTPointwiseSplit T (nativeD5OriginalSixOrderedAtlas K a))
    {D : Type*} [Category D] (embed : (literalSixChartScheme K).Modules ⥤ D) {S : ℤ → D ⥤ D}
    (tilts : Tilts S (embed.obj T))
    (ext :
      let P := nativeD5OriginalSixLocalizedFaces K T point
      let U := nativeD5OriginalSixOrderedAtlas K
      let a := nativeActualContractionGammaHom (nativeD5SixToActualCartan K)
      letI : ∀ s, Algebra (OriginalParameters K) (NativeActualCechEndSlot U T s) := fun s =>
        nativeActualEndOnOpenBaseAlgebra a (nativeAtlasFiniteIntersection U s) T
      let r := (P.nonemptyRestrictions a).asStrict.edges
      ∀ n : ℕ, (embed.obj T ⟶ (S ((n : ℤ) + 1)).obj (embed.obj T)) ≃
        positive (delta r 0) (fun k => delta r (k+1)) n) :
    nativeActualOriginalAugmentedRow (nativeD5OriginalSixLocalizedFaces K T point)
      (nativeActualContractionGammaHom (nativeD5SixToActualCartan K)) := by
  exact (nativeD5OriginalSixLocalizedFaces K T point).actualAugmentedCech_of_sameOriginalTilting
    (nativeActualContractionGammaHom (nativeD5SixToActualCartan K))
    (nativeD5OriginalSixOrderedAtlas_cover K) (nativeD5OriginalSixCechZeroOverlap K T point)
    embed tilts ext

#print axioms nativeD5OriginalSixAugmented_fromSameTilting
end HigherReconstruction.D5ActualAffine
end
