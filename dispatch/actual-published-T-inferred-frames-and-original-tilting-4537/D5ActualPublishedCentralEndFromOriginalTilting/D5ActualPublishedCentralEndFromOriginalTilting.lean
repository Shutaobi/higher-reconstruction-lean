import D5ActualPublishedCentralEndFromOriginalChoice
import D5ActualPublishedNativeFramesOfSameBundle
import D5ActualOriginalSixAugmentedFromTilting

/-! From the genuinely selected original tilting bundle and its
exact ordered Cech/derived-Hom comparison, obtain the actual time
reduction on the original same published bundle. No completed
acyclicity, time-regularity, or separate native frame premise. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HigherReconstruction.D5Contact.Formal.Geometry.Generation
open HROriginalKMOriginalCartanBase
open HROriginalSecondSixthGlue HROriginalKMSixArcGlued HROriginalKMSixArcToOld HROriginalKMSixCompletedToArc
open HROriginalPublishedIndependentCompleted HROriginalPublishedCentralCut Moment.Transfer.GeometryMap.Reduction
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

set_option maxHeartbeats 400000 in
theorem nativeD5PublishedCentralEndSpecialization_from_originalTilting
    (T₀ : (literalSixChartScheme K).Modules)
    (T₁ : (originalSixArcGlued K c).Modules)
    (T₂ : (publishedIndependentCompleted K c i hi).Modules)
    (T' : (publishedCompletedCentralSurface K c i hi).Modules)
    (η₁ : NativeActualRelativeSectionUnit (originalSixArcToOld K c) T₀ T₁)
    (η₂ : NativeActualRelativeSectionUnit (originalSixCompletedToArc K c i hi) T₁
      (nativeD5PublishedBundleAsNative K c i hi T₂))
    (aff₁ : η₁.AffineLocalTensorInput) (aff₂ : η₂.AffineLocalTensorInput)
    (point₀ : ∀ a, NativeActualTPointwiseSplit T₀ (nativeD5OriginalSixOrderedAtlas K a))
    (point₁ : ∀ a, NativeActualTPointwiseSplit T₁ (nativeD5ArcSixOrderedAtlas K c a))
    (point₂ : ∀ a, NativeActualTPointwiseSplit T₂ (nativeD5PublishedCompletedOrderedAtlas K c i hi a))
    (point' : ∀ a, NativeActualTPointwiseSplit T' (nativeD5PublishedCentralOrderedAtlas K c i hi a))
    (η : NativeActualRelativeSectionUnit (publishedCompletedCentralSurface_toGraph K c i hi) T₂ T')
    (hη : ∀ (s : Finset (Fin 6)), s.Nonempty →
      η.IsActualAffineBaseChange (nativeAtlasFiniteIntersection (nativeD5PublishedCompletedOrderedAtlas K c i hi) s))
    {D : Type*} [Category D] (embed : (literalSixChartScheme K).Modules ⥤ D) {S : ℤ → D ⥤ D}
    (tilts : Tilts S (embed.obj T₀))
    (extensionalCech :
      let P := nativeD5OriginalSixLocalizedFaces K T₀ point₀
      let U := nativeD5OriginalSixOrderedAtlas K
      let a := nativeActualContractionGammaHom (nativeD5SixToActualCartan K)
      letI : ∀ s, Algebra (OriginalParameters K) (NativeActualCechEndSlot U T₀ s) := fun s =>
        nativeActualEndOnOpenBaseAlgebra a (nativeAtlasFiniteIntersection U s) T₀
      let r := (P.nonemptyRestrictions a).asStrict.edges
      ∀ n : ℕ, (embed.obj T₀ ⟶ (S ((n : ℤ) + 1)).obj (embed.obj T₀)) ≃
        positive (delta r 0) (fun k => delta r (k+1)) n) :
    let U := nativeD5PublishedCompletedOrderedAtlas K c i hi
    let V := nativeActualInverseAtlas (publishedCompletedCentralSurface_toGraph K c i hi) U
    let α := nativeD5PublishedCompletedGammaForTimeCut K c i hi
    let β := nativeD5PublishedCentralGamma K c i hi
    letI : Algebra (Local.BaseRing c) (centralRing K) := nativeD5PublishedCentralScalarAlgebra K c
    letI : Algebra (Local.BaseRing c) (End T₂) := nativeActualGlobalEndBaseAlgebra α T₂
    letI : Algebra (centralRing K) (End T') := nativeActualGlobalEndBaseAlgebra β T'
    letI : ∀ s, Algebra (Local.BaseRing c) (NativeActualCechEndSlot U T₂ s) := fun s =>
      nativeActualEndOnOpenBaseAlgebra α (nativeAtlasFiniteIntersection U s) T₂
    let C := nativeD5PublishedCentralSameBundleCech K c i hi T₂ T' η hη
    let P := nativeD5PublishedCompletedCechFaces K c i hi T₂ point₂
    ∃ cut : Time.MarkedSpecialization (Γ := End T₂) (Δ := End T') (timeMap c), ∀ x : End T₂,
      nativeActualCechOriginalAugmentation T' V β (cut.red x) =
        C.actualTimeCutZeroAlgHom P (nativeActualCechOriginalAugmentation T₂ U α x) := by
  have original := nativeD5OriginalSixAugmented_fromSameTilting K T₀ point₀ embed tilts extensionalCech
  exact nativeD5PublishedCentralEndSpecialization_from_originalChoice K c i hi T₀ T₁ T₂ T'
    η₁ η₂ aff₁ aff₂ point₀ point₁ (nativeD5PublishedCompletedFrames_on_same_native K c i hi T₂ point₂)
    point₂ point' η hη original

#print axioms nativeD5PublishedCentralEndSpecialization_from_originalTilting
end HigherReconstruction.D5ActualAffine
end
