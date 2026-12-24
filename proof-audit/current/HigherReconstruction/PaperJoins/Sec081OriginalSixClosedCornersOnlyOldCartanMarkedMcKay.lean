import HigherReconstruction.PaperJoins.Sec081OriginalTautologicalImageMarkOnStructuralAugmentation
import HigherReconstruction.PaperJoins.Sec081OriginalSixKarQuiverMarksAndCompletedPhysicalKappaCorners
import HigherReconstruction.PaperJoins.Sec081ActualClosedKarAlgebraFromOldCartanWithAllOriginalMarks

/-! The six closed labels are required on the fixed old central McKay
presentation only. We derive all residue characters and their corner
nilpotence in the actual completed module End_R(ΓT)/m. No source at κ,
eigenbasis, closed quotient, or six new fits on the completed family. -/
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
open HigherReconstruction.D5Contact.Formal.Geometry.Cech.Time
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


variable [IsLocalRing (centralRing K)]
namespace NativeD5WholeCentralSameOriginalUnits
variable (P : NativeD5WholeCentralSameOriginalUnits K c i hi
  (U := U) (U₀ := U₀) (T := T) (V₀ := V₀) (Vt := Vt))
variable (hc : P.oldToCompleted.IsCanonicalPullbackUnit) (Kar : NativeActualOriginalKarMarkedChoice U)
abbrev originalZeroCartanSheafPhysicalFibre81 (K : Type u) [Field K] [CharZero K]
    (c i : K) (hi : i^2 = -1) [IsLocalRing (centralRing K)] (V : (publishedCompletedCentralSurface K c i hi).Modules) :=
  letI := nativeActualGlobalEndBaseAlgebra (nativeD5PublishedCentralGamma K c i hi) V
  (End V) ⧸ originalAlgebraClosedScalarIdeal81 (centralRing K) (End V)

include P Kar in
def originalZeroCartanFixedKarMarkAtKappa81
    (f₀ : ∀ a, NativeActualTPointwiseSplit V₀ (nativeD5PublishedCentralOrderedAtlas K c i hi a))
    (j : ClosedFibreVertex22) :
    originalZeroCartanSheafPhysicalFibre81 K c i hi V₀ := by
  letI := nativeActualGlobalEndBaseAlgebra (nativeD5PublishedCentralGamma K c i hi) V₀
  letI := nativeActualOldCartanEndAlgebra U
  exact Ideal.Quotient.mk _ (P.actualCentralOrigZeroEndHom f₀ (Kar.actualOrdinaryDiagram.E j))

theorem originalSixCornerCharactersOnCompletedKarArcFromZeroCartanMcKay81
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
    [Algebra K (originalZeroCartanSheafPhysicalFibre81 K c i hi V₀)]
    (χ₀ : ClosedFibreVertex22 → (originalZeroCartanSheafPhysicalFibre81 K c i hi V₀) →ₐ[K] K)
    (labels₀ : ∀ j k, χ₀ j (P.originalZeroCartanFixedKarMarkAtKappa81 Kar f₀ k) = if k = j then 1 else 0)
    (nil₀ : ∀ d, (∀ j, χ₀ j d = 0) → IsNilpotent d) :
    let a := nativeD5PublishedCompletedGammaForTimeCut K c i hi
    letI := nativeActualGlobalEndBaseAlgebra a T
    letI := nativeActualGlobalEndBaseAlgebra (nativeD5PublishedCentralGamma K c i hi) V₀
    letI := nativeActualGlobalSectionBaseModule a T
    let R := Local.BaseRing c
    let E := P.originalSixKarMarkOnCompletedSheaf81 hc Kar
    let M : ClosedFibreVertex22 → Type u := fun j => (NativeActualGlobalSections (image (E j).asHom) : Type u)
    letI : ∀ j, Module R (M j) := fun j => nativeActualGlobalSectionBaseModule a (image (E j).asHom)
    let π := physicalEndResidue22 R (NativeActualGlobalSections T)
    let jv := fun j => nativeActualGlobalSectionBaseMap a (image.ι (E j).asHom)
    let sv := fun j => nativeActualGlobalSectionBaseMap a (factorThruImage (E j).asHom)
    ∃ H : originalZeroCartanSheafPhysicalFibre81 K c i hi V₀ ≃+* physicalEndFibre22 R (NativeActualGlobalSections T),
      (∀ e : End U, H (Ideal.Quotient.mk _ (P.actualCentralOrigZeroEndHom f₀ e)) =
        π (nativeActualGlobalEndPush a T (P.oldToCompleted.originalCanonicalEndRingHom81 hc e))) ∧
      ∃ ξ : ClosedFibreVertex22 → physicalEndFibre22 R (NativeActualGlobalSections T) →+* K,
        (∀ j d, ξ j (H d) = χ₀ j d) ∧
        ∀ j, ∃ localχ : Module.End R (M j) →+* K,
          (∀ h, localχ h = ξ j (π ((jv j).comp (h.comp (sv j))))) ∧
          ∀ h, localχ h = 0 → ∃ n : ℕ, h^(n+1) ∈ maximalIdeal R • (⊤ : Submodule R (Module.End R (M j))) := by
  let a := nativeD5PublishedCompletedGammaForTimeCut K c i hi
  let b := nativeD5PublishedCentralGamma K c i hi
  letI := nativeActualGlobalEndBaseAlgebra a T
  letI := nativeActualGlobalEndBaseAlgebra b V₀
  letI := nativeActualGlobalSectionBaseModule a T
  letI := nativeActualOldCartanEndAlgebra U
  let H0 := P.oldToCompleted.originalCanonicalEndRingHom81 hc
  let j := P.oldToCompleted.pullOriginalFreeInclusion Kar.unit
  let p := P.oldToCompleted.pullOriginalFreeProjection hc Kar.projection
  have split : j ≫ p = 𝟙 _ := P.oldToCompleted.pullOriginalFreeInclusion_projection hc Kar.unit Kar.projection Kar.isSplit
  obtain ⟨_, _, _, hcentral⟩ := P.originalLiteralTimeGammaAndAllOldKarActionsFromZeroMarkedMcKay81
    f₀ ft Kar.unit Kar.projection Kar.isSplit l v lv φ free
  have hq := originalPublishedGlobalEndPushFromOldTiltingAndCentralAction81 K c i hi
    (nativeD5IndependentOldTransportedBundle K U) T₁ T Vt η₁ η₂ aff₁ aff₂ point₀ point₁ point ft
    P.completedToCentral hη hCanon embed tilts realCech j p split finiteEnd hcentral
  obtain ⟨eu,euKar⟩ := P.originalCompletedKappaIsTheOldCartanKappaWithAllKarMarks81
    hc f₀ ft T₁ η₁ η₂ aff₁ aff₂ point₀ point₁ point hη hCanon embed tilts realCech
  let push := nativeActualGlobalEndPush a T
  let qE := AlgEquiv.ofBijective push hq
  let eqp := originalClosedScalarAlgTransport81 qE
  let H : originalZeroCartanSheafPhysicalFibre81 K c i hi V₀ ≃+*
      physicalEndFibre22 (Local.BaseRing c) (NativeActualGlobalSections T) := eu.symm.trans eqp
  let π := physicalEndResidue22 (Local.BaseRing c) (NativeActualGlobalSections T)
  have readsAll (e : End U) : H (Ideal.Quotient.mk _ (P.actualCentralOrigZeroEndHom f₀ e)) = π (push (H0 e)) := by
    rw [← euKar e]
    exact congrArg eqp (eu.symm_apply_apply _)
  let E := P.originalSixKarMarkOnCompletedSheaf81 hc Kar
  let M : ClosedFibreVertex22 → Type u := fun z => (NativeActualGlobalSections (image (E z).asHom) : Type u)
  letI : ∀ z, Module (Local.BaseRing c) (M z) := fun z => nativeActualGlobalSectionBaseModule a (image (E z).asHom)
  let o := P.originalZeroCartanFixedKarMarkAtKappa81 Kar f₀
  let jv := fun z => nativeActualGlobalSectionBaseMap a (image.ι (E z).asHom)
  let sv := fun z => nativeActualGlobalSectionBaseMap a (factorThruImage (E z).asHom)
  have hs (z : ClosedFibreVertex22) : (sv z).comp (jv z) = LinearMap.id := by
    apply LinearMap.ext
    intro x
    change nativeActualGlobalSectionBaseMap a (image.ι (E z).asHom ≫ factorThruImage (E z).asHom) x = x
    rw [HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift.originalTautologicalImageSplit81 (E z) (P.originalSixKarMarkOnCompletedSheaf_idem81 hc Kar z)]
    rfl
  have fac (z : ClosedFibreVertex22) : (jv z).comp (sv z) = push (E z) := by
    apply LinearMap.ext
    intro x
    change nativeActualGlobalSectionBaseMap a (factorThruImage (E z).asHom ≫ image.ι (E z).asHom) x = push (E z) x
    rw [image.fac]
    rfl
  have marks (z : ClosedFibreVertex22) : H (o z) = π ((jv z).comp (sv z)) :=
    (readsAll (Kar.actualOrdinaryDiagram.E z)).trans (congrArg π (fac z).symm)
  have live (z : ClosedFibreVertex22) : π ((jv z).comp (sv z)) ≠ 0 := by
    intro hz
    have oz : o z = 0 := H.injective ((marks z).trans (hz.trans (map_zero H).symm))
    have fail : (0 : K) = 1 := by
      simpa only [show P.originalZeroCartanFixedKarMarkAtKappa81 Kar f₀ z = 0 from oz, map_zero, if_pos rfl]
        using labels₀ z z
    exact zero_ne_one fail
  obtain ⟨ξ,readχ,hit,small⟩ := originalSixPhysicalCornerSmall22 M jv sv hs χ₀ o labels₀ nil₀ H.toRingHom H.surjective marks live
  refine ⟨H, readsAll, ξ, readχ, ?_⟩
  intro z
  exact ⟨originalCornerCharacter22 (jv z) (sv z) (hs z) ((ξ z).comp π) (hit z), fun _ => rfl, small z⟩

#print axioms originalSixCornerCharactersOnCompletedKarArcFromZeroCartanMcKay81
end NativeD5WholeCentralSameOriginalUnits
end HigherReconstruction.D5ActualAffine
end
