import HigherReconstruction.PaperJoins.Sec081CanonicalOriginalKarEndPullAndFreeMark
import HigherReconstruction.PaperJoins.Sec081OriginalSixKappaPhysicalCornersFromTheSameSheaf
import HigherReconstruction.PaperJoins.Sec081GenuineGlobalEndQROnGivenKarArcAndCompletedFamily
import HigherReconstruction.PaperJoins.Sec081OriginalOldCentralMarkedMcKayInducesActualTimeFibreAction
import D5ActualOriginalKarMarkedChoice
import D5ActualIndependentOldChosenBundleCompletedPointing

/-! On the single original Karmazyn object and the single completed sheaf.
The coefficient quotient is fixed by the literal physical map; the marked
old six operators are pulled, not selected in the target. The independent
closed-fibre presentation/character-nil assertion is still an input. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite IsLocalRing
open HigherReconstruction.D5Contact.Formal.Geometry
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HigherReconstruction.D5Contact.Formal.Geometry.Generation
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMArcManuscriptCoordinates
open HROriginalKMOriginalCartanBase HROriginalKMIndependentOldRawAtlas
open HROriginalSecondSixthGlue HROriginalKMSixArcGlued HROriginalKMSixArcToOld HROriginalKMSixCompletedToArc
open HROriginalPublishedIndependentCompleted HROriginalPublishedCentralCut
open HROriginalPublishedIndependentArc Moment.Transfer.GeometryMap.Reduction
attribute [local instance] HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.local_ring
attribute [local instance] HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.noeth
universe u
set_option autoImplicit false
set_option maxRecDepth 7500
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 190000
variable {K : Type u} [Field K] [CharZero K] {c i : K} {hi : i ^ 2 = -1}
variable {U : (independentOldRawScheme K).Modules} {U₀ : (independentOldZeroCartanScheme K).Modules}
variable {T : (publishedIndependentCompleted K c i hi).Modules}
variable {V₀ Vt : (publishedCompletedCentralSurface K c i hi).Modules}

abbrev originalPhysicalClosedKarIdeal81 (c i : K) (hi : i^2 = -1)
    (T : (publishedIndependentCompleted K c i hi).Modules) : Ideal (End T) :=
  let a := nativeD5PublishedCompletedGammaForTimeCut K c i hi
  letI := nativeActualGlobalEndBaseAlgebra a T
  letI := nativeActualGlobalSectionBaseModule a T
  RingHom.ker ((physicalEndResidue22 (Local.BaseRing c) (NativeActualGlobalSections T)).comp
    (nativeActualGlobalEndPush a T).toRingHom)

namespace NativeD5WholeCentralSameOriginalUnits
variable (P : NativeD5WholeCentralSameOriginalUnits K c i hi
  (U := U) (U₀ := U₀) (T := T) (V₀ := V₀) (Vt := Vt))
variable (hc : P.oldToCompleted.IsCanonicalPullbackUnit) (Kar : NativeActualOriginalKarMarkedChoice U)

def originalSixKarMarkOnCompletedSheaf81 (j : ClosedFibreVertex22) : End T :=
  letI := nativeActualOldCartanEndAlgebra U
  P.oldToCompleted.originalCanonicalEndRingHom81 hc (Kar.actualOrdinaryDiagram.E j)

theorem originalSixKarMarkOnCompletedSheaf_idem81 (j : ClosedFibreVertex22) :
    IsIdempotentElem (P.originalSixKarMarkOnCompletedSheaf81 hc Kar j) := by
  letI := nativeActualOldCartanEndAlgebra U
  have h : IsIdempotentElem (Kar.actualOrdinaryDiagram.E j) := by
    simpa only [if_pos rfl] using Kar.actualOrdinaryDiagram.ortho j j
  exact h.map (P.oldToCompleted.originalCanonicalEndRingHom81 hc)

theorem originalSixKarMarkOnCompletedSheaf_free81 :
    P.originalSixKarMarkOnCompletedSheaf81 hc Kar none =
      End.of (P.oldToCompleted.pullOriginalFreeProjection hc Kar.projection ≫
        P.oldToCompleted.pullOriginalFreeInclusion Kar.unit) := by
  letI := nativeActualOldCartanEndAlgebra U
  exact (congrArg (P.oldToCompleted.originalCanonicalEndRingHom81 hc) Kar.actualOrdinaryDiagram_reads_free).trans
    (P.oldToCompleted.originalCanonicalEnd_preserves_namedFree81 hc Kar.unit Kar.projection)

theorem originalPhysicalKappaCornersOfOriginalKarArc81
    (f₀ : ∀ a, NativeActualTPointwiseSplit V₀ (nativeD5PublishedCentralOrderedAtlas K c i hi a))
    (ft : ∀ a, NativeActualTPointwiseSplit Vt (nativeD5PublishedCentralOrderedAtlas K c i hi a))
    (T₁ : (originalSixArcGlued K c).Modules)
    (η₁ : NativeActualRelativeSectionUnit (originalSixArcToOld K c) (nativeD5IndependentOldTransportedBundle K U) T₁)
    (η₂ : NativeActualRelativeSectionUnit (originalSixCompletedToArc K c i hi) T₁
      (nativeD5PublishedBundleAsNative K c i hi T))
    (aff₁ : η₁.AffineLocalTensorInput) (aff₂ : η₂.AffineLocalTensorInput)
    (point₀ : ∀ a, NativeActualTPointwiseSplit (nativeD5IndependentOldTransportedBundle K U) (nativeD5OriginalSixOrderedAtlas K a))
    (point₁ : ∀ a, NativeActualTPointwiseSplit T₁ (nativeD5ArcSixOrderedAtlas K c a))
    (point : ∀ a, NativeActualTPointwiseSplit T (nativeD5PublishedCompletedOrderedAtlas K c i hi a))
    (hη : ∀ (s : Finset (Fin 6)), s.Nonempty →
      P.completedToCentral.IsActualAffineBaseChange (nativeAtlasFiniteIntersection (nativeD5PublishedCompletedOrderedAtlas K c i hi) s))
    (hCanon : P.completedToCentral.IsCanonicalPullbackUnit)
    {D : Type*} [Category D] (embed : (literalSixChartScheme K).Modules ⥤ D) {S : ℤ → D ⥤ D}
    (tilts : Tilts S (embed.obj (nativeD5IndependentOldTransportedBundle K U)))
    (realCech :
      let P := nativeD5OriginalSixLocalizedFaces K (nativeD5IndependentOldTransportedBundle K U) point₀
      let Ω := nativeD5OriginalSixOrderedAtlas K
      let a := nativeActualContractionGammaHom (nativeD5SixToActualCartan K)
      letI : ∀ s, Algebra (OriginalParameters K) (NativeActualCechEndSlot Ω (nativeD5IndependentOldTransportedBundle K U) s) := fun s =>
        nativeActualEndOnOpenBaseAlgebra a (nativeAtlasFiniteIntersection Ω s) (nativeD5IndependentOldTransportedBundle K U)
      let r := (P.nonemptyRestrictions a).asStrict.edges
      ∀ n : ℕ, (embed.obj (nativeD5IndependentOldTransportedBundle K U) ⟶ (S ((n : ℤ) + 1)).obj (embed.obj (nativeD5IndependentOldTransportedBundle K U))) ≃
        positive (delta r 0) (fun k => delta r (k+1)) n)
    {N : Type u} [AddCommGroup N] [Module (centralRing K) N] [Module.IsReflexive (centralRing K) N]
    (l : N →ₗ[centralRing K] centralRing K) (v : N) (lv : l v = 1)
    (φ : letI := nativeActualGlobalEndBaseAlgebra (nativeD5PublishedCentralGamma K c i hi) V₀
      End V₀ ≃ₐ[centralRing K] (Module.End (centralRing K) N)ᵐᵒᵖ)
    (free : φ (P.actualCentralOrigZeroMark f₀ Kar.unit Kar.projection) =
        MulOpposite.op (originalMarkedRankOneOp81 l v))
    (finiteEnd : letI := nativeActualGlobalEndBaseAlgebra (nativeD5PublishedCompletedGammaForTimeCut K c i hi) T;
      Module.Finite (Local.BaseRing c) (End T))
    [Algebra K ((End T) ⧸ originalPhysicalClosedKarIdeal81 c i hi T)]
    (χ : ClosedFibreVertex22 → ((End T) ⧸ originalPhysicalClosedKarIdeal81 c i hi T) →ₐ[K] K)
    (label : ∀ j k, χ j (Ideal.Quotient.mk _ (P.originalSixKarMarkOnCompletedSheaf81 hc Kar k)) =
      if k = j then 1 else 0)
    (nil : ∀ d, (∀ j, χ j d = 0) → IsNilpotent d) :
    let a := nativeD5PublishedCompletedGammaForTimeCut K c i hi
    letI := nativeActualGlobalSectionBaseModule a T
    let R := Local.BaseRing c
    let E := P.originalSixKarMarkOnCompletedSheaf81 hc Kar
    let J := originalPhysicalClosedKarIdeal81 c i hi T
    let M : ClosedFibreVertex22 → Type u := fun j => (NativeActualGlobalSections (image (E j).asHom) : Type u)
    letI : ∀ j, Module R (M j) := fun j => nativeActualGlobalSectionBaseModule a (image (E j).asHom)
    let π := physicalEndResidue22 R (NativeActualGlobalSections T)
    let jv := fun j => nativeActualGlobalSectionBaseMap a (image.ι (E j).asHom)
    let sv := fun j => nativeActualGlobalSectionBaseMap a (factorThruImage (E j).asHom)
    Function.Bijective (nativeActualGlobalEndPush a T) ∧
      ∃ ξ : ClosedFibreVertex22 → physicalEndFibre22 R (NativeActualGlobalSections T) →+* K,
        (∀ j d, ξ j (originalSheafEndToKappaResidue81 a T J le_rfl d) = χ j d) ∧
        ∀ j, ∃ loc : Module.End R (M j) →+* K,
          (∀ h, loc h = ξ j (π ((jv j).comp (h.comp (sv j))))) ∧
          ∀ h, loc h = 0 → ∃ n : ℕ, h^(n+1) ∈ maximalIdeal R • (⊤ : Submodule R (Module.End R (M j))) := by
  let a := nativeD5PublishedCompletedGammaForTimeCut K c i hi
  letI := nativeActualGlobalEndBaseAlgebra a T
  letI := nativeActualGlobalSectionBaseModule a T
  letI : Module.Finite (Local.BaseRing c) (End T) := finiteEnd
  let j := P.oldToCompleted.pullOriginalFreeInclusion Kar.unit
  let p := P.oldToCompleted.pullOriginalFreeProjection hc Kar.projection
  have split : j ≫ p = 𝟙 _ :=
    P.oldToCompleted.pullOriginalFreeInclusion_projection hc Kar.unit Kar.projection Kar.isSplit
  obtain ⟨_, _, _, hcentral⟩ := P.originalLiteralTimeGammaAndAllOldKarActionsFromZeroMarkedMcKay81
    f₀ ft Kar.unit Kar.projection Kar.isSplit l v lv φ free
  have hq := originalPublishedGlobalEndPushFromOldTiltingAndCentralAction81 K c i hi
    (nativeD5IndependentOldTransportedBundle K U) T₁ T Vt η₁ η₂ aff₁ aff₂ point₀ point₁ point ft
    P.completedToCentral hη hCanon embed tilts realCech j p split finiteEnd hcentral
  let ev : End T →ₗ[Local.BaseRing c] NativeActualGlobalSections T :=
    (LinearMap.applyₗ (R := Local.BaseRing c) (originalFreeUnitVector81 j)).comp (nativeActualGlobalEndPush a T).toLinearMap
  have finite : Module.Finite (Local.BaseRing c) (NativeActualGlobalSections T) := Module.Finite.of_surjective ev
    (fun x => ⟨nativeActualOriginalGlobalSectionColumn a p x,
      nativeActualOriginalGlobalSectionColumn_reads a p j split x⟩)
  exact ⟨hq, originalSixKappaCornersOfActualSheaf81 a T (originalPhysicalClosedKarIdeal81 c i hi T)
    le_rfl finite hq (P.originalSixKarMarkOnCompletedSheaf81 hc Kar)
    (P.originalSixKarMarkOnCompletedSheaf_idem81 hc Kar) χ label nil⟩

#print axioms originalSixKarMarkOnCompletedSheaf_free81
#print axioms originalPhysicalKappaCornersOfOriginalKarArc81
end NativeD5WholeCentralSameOriginalUnits
end HigherReconstruction.D5ActualAffine
end
