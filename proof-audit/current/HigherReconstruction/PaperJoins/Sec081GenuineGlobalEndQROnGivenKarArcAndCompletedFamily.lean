import HigherReconstruction.PaperJoins.Sec081OriginalGlobalEndPushThroughActualCentralSurface
import D5ActualPublishedCentralEndFromOriginalTilting
import D5ActualPublishedCentralTimeCutPulledFree

/-! Original Kar family, arc, completed same sheaf, and its actual central
surface. The two original affine pullback units and tilting row *produce*
the t-specialization. The one original projector is pulled, its mark reads
automatically, and regularity of t on the actual ΓT follows from the
degree-zero six-open frame. No q₀, β_Γ, cut, right free split, read mark,
regularity assumption or finite ΓT is retained. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HigherReconstruction.D5Contact.Formal.Geometry.Generation
open HROriginalKMOriginalCartanBase
open HROriginalSecondSixthGlue HROriginalKMSixArcGlued HROriginalKMSixArcToOld HROriginalKMSixCompletedToArc
open HROriginalPublishedIndependentCompleted HROriginalPublishedCentralCut Moment.Transfer.GeometryMap.Reduction
attribute [local instance] HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.local_ring
attribute [local instance] HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.noeth
universe u
set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 160000
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

theorem originalPublishedGlobalEndPushFromOldTiltingAndCentralAction81
    (T₀ : (literalSixChartScheme K).Modules)
    (T₁ : (originalSixArcGlued K c).Modules)
    (T : (publishedIndependentCompleted K c i hi).Modules)
    (V : (publishedCompletedCentralSurface K c i hi).Modules)
    (η₁ : NativeActualRelativeSectionUnit (originalSixArcToOld K c) T₀ T₁)
    (η₂ : NativeActualRelativeSectionUnit (originalSixCompletedToArc K c i hi) T₁
      (nativeD5PublishedBundleAsNative K c i hi T))
    (aff₁ : η₁.AffineLocalTensorInput) (aff₂ : η₂.AffineLocalTensorInput)
    (point₀ : ∀ a, NativeActualTPointwiseSplit T₀ (nativeD5OriginalSixOrderedAtlas K a))
    (point₁ : ∀ a, NativeActualTPointwiseSplit T₁ (nativeD5ArcSixOrderedAtlas K c a))
    (point : ∀ a, NativeActualTPointwiseSplit T (nativeD5PublishedCompletedOrderedAtlas K c i hi a))
    (point' : ∀ a, NativeActualTPointwiseSplit V (nativeD5PublishedCentralOrderedAtlas K c i hi a))
    (η : NativeActualRelativeSectionUnit (publishedCompletedCentralSurface_toGraph K c i hi) T V)
    (hη : ∀ (s : Finset (Fin 6)), s.Nonempty →
      η.IsActualAffineBaseChange (nativeAtlasFiniteIntersection (nativeD5PublishedCompletedOrderedAtlas K c i hi) s))
    (hCanon : η.IsCanonicalPullbackUnit)
    {D : Type*} [Category D] (embed : (literalSixChartScheme K).Modules ⥤ D) {S : ℤ → D ⥤ D}
    (tilts : Tilts S (embed.obj T₀))
    (realCech :
      let P := nativeD5OriginalSixLocalizedFaces K T₀ point₀
      let U := nativeD5OriginalSixOrderedAtlas K
      let a := nativeActualContractionGammaHom (nativeD5SixToActualCartan K)
      letI : ∀ s, Algebra (OriginalParameters K) (NativeActualCechEndSlot U T₀ s) := fun s =>
        nativeActualEndOnOpenBaseAlgebra a (nativeAtlasFiniteIntersection U s) T₀
      let r := (P.nonemptyRestrictions a).asStrict.edges
      ∀ n : ℕ, (embed.obj T₀ ⟶ (S ((n : ℤ) + 1)).obj (embed.obj T₀)) ≃
        positive (delta r 0) (fun k => delta r (k+1)) n)
    (j : nativeStructureModule (publishedIndependentCompleted K c i hi) ⟶ T)
    (p : T ⟶ nativeStructureModule (publishedIndependentCompleted K c i hi)) (split : j ≫ p = 𝟙 _)
    (finiteEnd : letI := nativeActualGlobalEndBaseAlgebra (nativeD5PublishedCompletedGammaForTimeCut K c i hi) T;
      Module.Finite (Local.BaseRing c) (CategoryTheory.End T))
    (central : Function.Bijective (nativeActualGlobalEndPush (nativeD5PublishedCentralGamma K c i hi) V)) :
    Function.Bijective (nativeActualGlobalEndPush (nativeD5PublishedCompletedGammaForTimeCut K c i hi) T) := by
  let a := nativeD5PublishedCompletedGammaForTimeCut K c i hi
  let b := nativeD5PublishedCentralGamma K c i hi
  let U := nativeD5PublishedCompletedOrderedAtlas K c i hi
  letI := nativeActualGlobalEndBaseAlgebra a T
  letI := nativeActualGlobalEndBaseAlgebra b V
  letI := nativeActualGlobalSectionBaseModule a T
  letI : ∀ s, Algebra (Local.BaseRing c) (NativeActualCechEndSlot U T s) :=
    fun s => nativeActualEndOnOpenBaseAlgebra a (nativeAtlasFiniteIntersection U s) T
  have A₀ := nativeD5OriginalSixAugmented_fromSameTilting K T₀ point₀ embed tilts realCech
  have AN := nativeD5PublishedCompletedFrames_on_same_native K c i hi T point
  have A := nativeD5PublishedCompletedAugmented_from_originalChoice K c i hi T₀ T₁ T
    η₁ η₂ aff₁ aff₂ point₀ point₁ AN point A₀
  obtain ⟨red,read⟩ := nativeD5PublishedCentralEndSpecialization_from_originalChoice
    K c i hi T₀ T₁ T V η₁ η₂ aff₁ aff₂ point₀ point₁ AN point point' η hη A₀
  have mark := nativeD5PublishedCentralTimeCut_reads_pulledFree K c i hi (hT:=point)
    (hT':=point') (η:=η) (hη:=hη) (hCanonical:=hCanon) (cut:=red) read j p
  let b₀ := nativeActualCechOriginalAugmentation T U a
  let e : NativeActualGlobalSections T →ₗ[Local.BaseRing c] Slots (NativeActualCechEndSlot U T) 0 :=
    b₀.toLinearMap.comp (nativeActualOriginalGlobalSectionColumn a p)
  have hinj : Function.Injective e :=
    A.inject.comp (nativeActualOriginalGlobalSectionColumn_injective a p j split)
  have regular : Time.Regular (Local.time c) (NativeActualGlobalSections T) := by
    intro x y eq
    apply hinj
    apply nativeD5PublishedCompletedTime_regularInSameSlots K c i hi T point 0
    exact (e.map_smul (Local.time c) x).symm.trans ((congrArg e eq).trans (e.map_smul (Local.time c) y))
  exact originalSheafGlobalEndPushOfActualCentralSurface81 (f := timeMap c) a b red p j
    (η.pullOriginalFreeProjection hCanon p) (η.pullOriginalFreeInclusion j) split
    (η.pullOriginalFreeInclusion_projection hCanon j p split) mark
    (Local.in_maximal c (Local.time c) (by simp)) regular finiteEnd central

#print axioms originalPublishedGlobalEndPushFromOldTiltingAndCentralAction81
end HigherReconstruction.D5ActualAffine
end
