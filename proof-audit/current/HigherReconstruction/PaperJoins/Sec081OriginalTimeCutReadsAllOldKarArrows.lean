import HigherReconstruction.PaperJoins.Sec081CanonicalOriginalKarEndPullAndFreeMark
import D5ActualPublishedCentralCutMarkedBaseChange
import D5ActualWholeCentralReadsAllOldEnd
import D5ActualMarkedSummandOriginalEndReads

/-! The genuine t-cut on *all* original Kar arrows/projectors. Equality is
on the physical sheaf, by local base-change generation plus Čech gluing;
it is not an axiom asserting agreement of two abstract ring presentations. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HROriginalKMIndependentOldRawAtlas HROriginalPublishedCentralCut
open HROriginalPublishedIndependentCompleted HROriginalPublishedIndependentArc
open HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.GeometryMap.Reduction
universe u
set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 135000
section Unique
variable {X Y : Scheme.{u}} {g : Y ⟶ X} {A : X.Modules} {B : Y.Modules}

private theorem originalSourceGeneratesAffinePullbackEnd81
    (η : NativeActualRelativeSectionUnit g A B) (W : X.Opens) (h : η.IsActualAffineBaseChange W)
    (p q : End B)
    (same : ∀ x : chartSections W A,
      evalLinear (g ⁻¹ᵁ W) B p (η.nat.app (op W) x) = evalLinear (g ⁻¹ᵁ W) B q (η.nat.app (op W) x)) :
    evalLinear (g ⁻¹ᵁ W) B p = evalLinear (g ⁻¹ᵁ W) B q := by
  let R : CommRingCat.{u} := X.presheaf.obj (op W)
  let D : CommRingCat.{u} := nativeActualPullbackRing g W
  letI : Algebra R D := (g.app W).hom.toAlgebra
  letI : Module R (chartSections (g ⁻¹ᵁ W) B) :=
    Module.compHom (chartSections (g ⁻¹ᵁ W) B) (g.app W).hom
  letI : IsScalarTower R D (chartSections (g ⁻¹ᵁ W) B) :=
    IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  have b : IsBaseChange D (η.sectionAt W) := h
  exact b.algHom_ext _ _ same

private theorem originalCoveredPullbackEndExt81
    {n : ℕ} {R : Type u} [CommRing R]
    (η : NativeActualRelativeSectionUnit g A B) (W : Fin n → X.Opens) (V : Fin n → Y.Opens)
    (same : ∀ s, g ⁻¹ᵁ nativeAtlasFiniteIntersection W s = nativeAtlasFiniteIntersection V s)
    (base : ∀ s : Finset (Fin n), s.Nonempty → η.IsActualAffineBaseChange (nativeAtlasFiniteIntersection W s))
    (F : NativeActualCechLocalizedFaces V B) (a : R →+* chartRing (⊤ : Y.Opens))
    (cover : (⨆ j, V j) = ⊤)
    (overlap : ∀ s t : Intersection n 0,
      NativeOriginalAtlasOverlapData B (nativeActualCechZeroOpen V s) (nativeActualCechZeroOpen V t))
    (p q : End B)
    (read : ∀ (s : Intersection n 0) (x : chartSections (nativeAtlasFiniteIntersection W s.val) A),
      evalLinear (g ⁻¹ᵁ nativeAtlasFiniteIntersection W s.val) B p
        (η.nat.app (op (nativeAtlasFiniteIntersection W s.val)) x) =
      evalLinear (g ⁻¹ᵁ nativeAtlasFiniteIntersection W s.val) B q
        (η.nat.app (op (nativeAtlasFiniteIntersection W s.val)) x)) : p = q := by
  apply F.originalEntry_injective a cover overlap
  funext s
  change evalLinear (nativeAtlasFiniteIntersection V s.val) B p =
    evalLinear (nativeAtlasFiniteIntersection V s.val) B q
  rw [← same]
  exact originalSourceGeneratesAffinePullbackEnd81 η _ (base _ (orderedCechIntersection_nonempty s)) p q (read s)
end Unique

variable {K : Type u} [Field K] [CharZero K] {c i : K} {hi : i^2 = -1}
variable {T : (publishedIndependentCompleted K c i hi).Modules}
variable {V : (publishedCompletedCentralSurface K c i hi).Modules}

theorem originalLiteralTCutOfEverySheafOperator81
    (fT : ∀ a, NativeActualTPointwiseSplit T (nativeD5PublishedCompletedOrderedAtlas K c i hi a))
    (fV : ∀ a, NativeActualTPointwiseSplit V (nativeD5PublishedCentralOrderedAtlas K c i hi a))
    (η : NativeActualRelativeSectionUnit (publishedCompletedCentralSurface_toGraph K c i hi) T V)
    (aff : ∀ (s : Finset (Fin 6)), s.Nonempty →
      η.IsActualAffineBaseChange (nativeAtlasFiniteIntersection (nativeD5PublishedCompletedOrderedAtlas K c i hi) s))
    (hc : η.IsCanonicalPullbackUnit)
    (cut : NativeD5PublishedActualCentralMarkedTimeCut K c i hi T V)
    (read : NativeD5PublishedCentralCutReadsOriginal K c i hi fT η aff cut)
    (e : End T) :
    letI := nativeActualGlobalEndBaseAlgebra (nativeD5PublishedCompletedGammaForTimeCut K c i hi) T
    letI := nativeActualGlobalEndBaseAlgebra (nativeD5PublishedCentralGamma K c i hi) V
    cut.red e = η.originalCanonicalEndRingHom81 hc e := by
  let g := publishedCompletedCentralSurface_toGraph K c i hi
  let W := nativeD5PublishedCompletedOrderedAtlas K c i hi
  let L := nativeD5PublishedCentralOrderedAtlas K c i hi
  letI := nativeActualGlobalEndBaseAlgebra (nativeD5PublishedCompletedGammaForTimeCut K c i hi) T
  letI := nativeActualGlobalEndBaseAlgebra (nativeD5PublishedCentralGamma K c i hi) V
  have matchingFiniteSections (s : Finset (Fin 6)) :
      g ⁻¹ᵁ nativeAtlasFiniteIntersection W s = nativeAtlasFiniteIntersection L s := by
    rw [nativeAtlasFiniteIntersection_preimage]
    exact congrArg (fun O => nativeAtlasFiniteIntersection O s)
      (funext (nativeD5PublishedCentralOrderedAtlas_inverse K c i hi)).symm
  apply originalCoveredPullbackEndExt81 η W L matchingFiniteSections aff (nativeD5PublishedCentralCechFaces K c i hi V fV)
    (nativeD5PublishedCentralGamma K c i hi) (nativeD5PublishedCentralOrderedAtlas_cover K c i hi)
    (nativeD5PublishedCentralCechZeroOverlap K c i hi V fV)
  intro s x
  exact (nativeD5PublishedCentralCut_intertwines_mark K c i hi (hT := fT) (η := η) (hη := aff)
    (cut := cut) read s e x).trans (η.originalCanonicalLiftOfEnd_reads81 hc e _ x).symm

namespace NativeD5WholeCentralSameOriginalUnits
variable {U : (independentOldRawScheme K).Modules} {U₀ : (independentOldZeroCartanScheme K).Modules}
variable {V₀ Vt : (publishedCompletedCentralSurface K c i hi).Modules}

theorem originalLiteralTCutReadsEveryOldArrow81
    (P : NativeD5WholeCentralSameOriginalUnits K c i hi
      (U:=U) (U₀:=U₀) (T:=T) (V₀:=V₀) (Vt:=Vt))
    (fT : ∀ a, NativeActualTPointwiseSplit T (nativeD5PublishedCompletedOrderedAtlas K c i hi a))
    (ft : ∀ a, NativeActualTPointwiseSplit Vt (nativeD5PublishedCentralOrderedAtlas K c i hi a))
    (aff : ∀ (s : Finset (Fin 6)), s.Nonempty → P.completedToCentral.IsActualAffineBaseChange
      (nativeAtlasFiniteIntersection (nativeD5PublishedCompletedOrderedAtlas K c i hi) s))
    (hc : P.oldToCompleted.IsCanonicalPullbackUnit) (ht : P.completedToCentral.IsCanonicalPullbackUnit)
    (cut : NativeD5PublishedActualCentralMarkedTimeCut K c i hi T Vt)
    (read : NativeD5PublishedCentralCutReadsOriginal K c i hi fT P.completedToCentral aff cut)
    (e : End U) :
    letI := nativeActualGlobalEndBaseAlgebra (nativeD5PublishedCompletedGammaForTimeCut K c i hi) T
    letI := nativeActualGlobalEndBaseAlgebra (nativeD5PublishedCentralGamma K c i hi) Vt
    cut.red (P.oldToCompleted.originalCanonicalEndRingHom81 hc e) = P.actualCentralTimeEndHom ft e := by
  let a := nativeD5PublishedCentralGamma K c i hi
  let W := nativeD5IndependentOldOrderedAtlas K
  let L := nativeD5PublishedCentralOrderedAtlas K c i hi
  let θ := nativeD5WholeCentralUnitViaLiteralTime K c i hi P.oldToCompleted P.completedToCentral
  let F := nativeD5PublishedCentralCechFaces K c i hi Vt ft
  let H := P.oldToCompleted.originalCanonicalEndRingHom81 hc
  let h := P.completedToCentral.originalCanonicalEndRingHom81 ht
  letI := nativeActualGlobalEndBaseAlgebra (nativeD5PublishedCompletedGammaForTimeCut K c i hi) T
  letI := nativeActualGlobalEndBaseAlgebra a Vt
  refine (originalLiteralTCutOfEverySheafOperator81 fT ft P.completedToCentral aff ht cut read (H e)).trans ?_
  apply originalCoveredPullbackEndExt81 θ W L P.asCechComparison.same P.asCechComparison.second F a
    (nativeD5PublishedCentralOrderedAtlas_cover K c i hi) (nativeD5PublishedCentralCechZeroOverlap K c i hi Vt ft)
  intro s x
  let O := nativeAtlasFiniteIntersection W s.val
  let g := publishedIndependentCompletedToArc K c i hi ≫ publishedIndependentArcToOld K c i hi
  have h1 := P.oldToCompleted.originalCanonicalLiftOfEnd_reads81 hc e O x
  have h2 := P.completedToCentral.originalCanonicalLiftOfEnd_reads81 ht (H e) (g ⁻¹ᵁ O)
    (P.oldToCompleted.nat.app (op O) x)
  have h3 := θ.originalEndThroughActualCoverHom_intertwinesMarkAt P.asCechComparison.same P.asCechComparison.second F a
    (nativeD5PublishedCentralOrderedAtlas_cover K c i hi) (nativeD5PublishedCentralCechZeroOverlap K c i hi Vt ft) e s x
  exact (h2.trans (congrArg (fun z => P.completedToCentral.nat.app (op (g ⁻¹ᵁ O)) z) h1)).trans h3.symm

#print axioms originalLiteralTCutReadsEveryOldArrow81
end NativeD5WholeCentralSameOriginalUnits
end HigherReconstruction.D5ActualAffine
end
