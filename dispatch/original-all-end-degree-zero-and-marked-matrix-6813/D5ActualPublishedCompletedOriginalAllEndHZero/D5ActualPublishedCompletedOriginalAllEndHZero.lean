import D5ActualOriginalEndThroughActualCover
import D5ActualPublishedCompletedOriginalCompositeAffineUnit
import D5ActualPublishedCompletedV2USixthWholeOriginalAugment
import D5ActualPublishedCompletedCechOverlap
import HROriginalKMPublishedCompletedSixAtlas

/-! The actual original ordinary End map on the published completed
six-cover. Only the literal affine units, their common inverse opens,
and degree-zero gluing are used, without any positive exactness. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Affine
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HROriginalSecondSixthGlue HROriginalKMSixArcGlued HROriginalKMSixArcToOld
open HROriginalKMSixCompletedToArc HROriginalPublishedIndependentCompleted
open HROriginalPublishedCompletedSixAtlas
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

theorem nativeD5PublishedCompletedOriginalAllEndCover :
    (⨆ b, nativeD5PublishedCompletedOrderedAtlas K c i hi b) = ⊤ := by
  apply le_antisymm le_top
  intro x _
  obtain ⟨a, y, hy⟩ := publishedCompletedSixCover_points K c i hi x
  obtain ⟨b, rfl⟩ := nativeD5SixChartIndex.surjective a
  apply le_iSup (nativeD5PublishedCompletedOrderedAtlas K c i hi) b
  change x ∈ Set.range (publishedCompletedSixIncl K c i hi (nativeD5SixChartIndex b)).base
  exact ⟨y, hy⟩

variable (T₀ : (literalSixChartScheme K).Modules) (T₁ : (originalSixArcGlued K c).Modules)
variable (T : (publishedIndependentCompleted K c i hi).Modules)
variable (η₁ : NativeActualRelativeSectionUnit (originalSixArcToOld K c) T₀ T₁)
variable (η₂ : NativeActualRelativeSectionUnit (originalSixCompletedToArc K c i hi) T₁
  (nativeD5PublishedBundleAsNative K c i hi T))
variable (aff₁ : η₁.AffineLocalTensorInput) (aff₂ : η₂.AffineLocalTensorInput)
variable (point : ∀ a, NativeActualTPointwiseSplit T (nativeD5PublishedCompletedOrderedAtlas K c i hi a))
local notation "A₀" => nativeD5OriginalSixOrderedAtlas K
local notation "A" => nativeD5PublishedCompletedOrderedAtlas K c i hi
local notation "ηp" => nativeD5PublishedCompletedOriginalSectionUnit K c i hi T₀ T₁ T η₁ η₂
local notation "hInv" => nativeD5PublishedCompletedOriginalFiniteFace_actualInverse K c i hi
local notation "hAff" => nativeD5PublishedCompletedOriginalSectionUnit_on_nonemptyFace K c i hi T₀ T₁ T η₁ η₂ aff₁ aff₂
local notation "P" => nativeD5PublishedCompletedCechFaces K c i hi T point
local notation "σ" => nativeD5PublishedCompletedOriginalSurfaceGamma K c i hi
local notation "hCov" => nativeD5PublishedCompletedOriginalAllEndCover K c i hi
local notation "hPair" => nativeD5PublishedCompletedCechZeroOverlap K c i hi T point

def nativeD5PublishedCompletedOriginalAllEndHZero : End T₀ →+* End T :=
  (ηp).originalEndThroughActualCoverHom hInv hAff P σ hCov hPair

theorem nativeD5PublishedCompletedOriginalAllEndHZero_reads (f : End T₀) (s : Intersection 6 0) :
    let hs : s.val.Nonempty := Finset.card_pos.mp (s.property.symm ▸ Nat.succ_pos 0)
    evalLinear (nativeActualCechZeroOpen A s) T
        (nativeD5PublishedCompletedOriginalAllEndHZero K c i hi T₀ T₁ T η₁ η₂ aff₁ aff₂ point f) =
      (ηp).originalGlobalEndRingOnOpen (nativeAtlasFiniteIntersection A₀ s.val)
        (hAff s.val hs) (hInv s.val) f :=
  (ηp).originalEndThroughActualCoverHom_reads hInv hAff P σ hCov hPair f s

#print axioms nativeD5PublishedCompletedOriginalAllEndCover
#print axioms nativeD5PublishedCompletedOriginalAllEndHZero
#print axioms nativeD5PublishedCompletedOriginalAllEndHZero_reads
end HigherReconstruction.D5ActualAffine
end
