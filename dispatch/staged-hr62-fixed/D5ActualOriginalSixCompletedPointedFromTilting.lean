import D5ActualOriginalSixCompletedPointedActualFlat
import D5ActualOriginalSixAugmentedFromTilting

/-! The fixed original tilting input and the Čech/Ext comparison
for its specified same sheaf suffice for the actual augmented row
used in the marked completion endpoint. Completion flatness and
the ordered finite-face ring squares are proved, not assumptions. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HigherReconstruction.D5Contact.Formal.Geometry.Generation
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue HROriginalKMSixArcGlued HROriginalKMSixArcToOld
open HROriginalKMSixCompletedGlued HROriginalKMSixCompletedToArc HROriginalKMOriginalCartanBase
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

def nativeD5OriginalSixActualCompletedPointed_fromSameTilting
    (T₀ : (literalSixChartScheme K).Modules) (T₁ : (originalSixArcGlued K c).Modules)
    (T₂ : (originalSixCompletedGlued K c i hi).Modules)
    (η₁ : NativeActualRelativeSectionUnit (originalSixArcToOld K c) T₀ T₁)
    (η₂ : NativeActualRelativeSectionUnit (originalSixCompletedToArc K c i hi) T₁ T₂)
    (aff₁ : η₁.AffineLocalTensorInput) (aff₂ : η₂.AffineLocalTensorInput)
    (point₀ : ∀ a, NativeActualTPointwiseSplit T₀ (nativeD5OriginalSixOrderedAtlas K a))
    (point₁ : ∀ a, NativeActualTPointwiseSplit T₁ (nativeD5ArcSixOrderedAtlas K c a))
    (point₂ : ∀ a, NativeActualTPointwiseSplit T₂ (nativeD5CompletedSixOrderedAtlas K c i hi a))
    {D : Type*} [Category D] (embed : (literalSixChartScheme K).Modules ⥤ D) {S : ℤ → D ⥤ D}
    (tilts : Tilts S (embed.obj T₀))
    (extComparison :
      let P := nativeD5OriginalSixLocalizedFaces K T₀ point₀
      let U := nativeD5OriginalSixOrderedAtlas K
      let a := nativeActualContractionGammaHom (nativeD5SixToActualCartan K)
      letI : ∀ s, Algebra (OriginalParameters K) (NativeActualCechEndSlot U T₀ s) := fun s =>
        nativeActualEndOnOpenBaseAlgebra a (nativeAtlasFiniteIntersection U s) T₀
      let r := (P.nonemptyRestrictions a).asStrict.edges
      ∀ n : ℕ, (embed.obj T₀ ⟶ (S ((n : ℤ) + 1)).obj (embed.obj T₀)) ≃
        positive (delta r 0) (fun k => delta r (k+1)) n) :=
  nativeD5OriginalSixActualCompletedPointed_of_actualFlat K c i hi T₀ T₁ T₂ η₁ η₂
    aff₁ aff₂ point₀ point₁ point₂
    (nativeD5OriginalSixAugmented_fromSameTilting K T₀ point₀ embed tilts extComparison)

#print axioms nativeD5OriginalSixActualCompletedPointed_fromSameTilting
end HigherReconstruction.D5ActualAffine
end
