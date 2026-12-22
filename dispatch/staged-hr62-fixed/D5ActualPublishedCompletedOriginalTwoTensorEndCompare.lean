import D5ActualPublishedCompletedOriginalTwoTensorEndSingleton
import D5ActualPublishedCompletedOriginalAllEndHZero

/-! Identify the conditional old two-tensor map with the ordinary
all-End map on the same published bundle. The tensor maps are not used
to construct the ordinary map or its singleton gluing. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry
open HigherReconstruction.D5Contact.Formal.Geometry.Affine
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open NativeActualCechLocalizedFaces
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue HROriginalKMSixArcGlued HROriginalKMSixArcToOld
open HROriginalKMSixCompletedToArc HROriginalPublishedIndependentCompleted
open HROriginalKMOriginalCartanBase
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)
variable (T₀ : (literalSixChartScheme K).Modules) (T₁ : (originalSixArcGlued K c).Modules)
variable (T : (publishedIndependentCompleted K c i hi).Modules)
variable (η₁ : NativeActualRelativeSectionUnit (originalSixArcToOld K c) T₀ T₁)
variable (η₂ : NativeActualRelativeSectionUnit (originalSixCompletedToArc K c i hi) T₁
  (nativeD5PublishedBundleAsNative K c i hi T))
variable (aff₁ : η₁.AffineLocalTensorInput) (aff₂ : η₂.AffineLocalTensorInput)
variable (point₀ : ∀ a, NativeActualTPointwiseSplit T₀ (nativeD5OriginalSixOrderedAtlas K a))
variable (point₁ : ∀ a, NativeActualTPointwiseSplit T₁ (nativeD5ArcSixOrderedAtlas K c a))
variable (point : ∀ a, NativeActualTPointwiseSplit T (nativeD5PublishedCompletedOrderedAtlas K c i hi a))
variable (augmented : nativeActualOriginalAugmentedRow (nativeD5OriginalSixLocalizedFaces K T₀ point₀)
  (nativeActualContractionGammaHom (nativeD5SixToActualCartan K)))

local notation "A₀" => nativeD5OriginalSixOrderedAtlas K
local notation "A" => nativeD5PublishedCompletedOrderedAtlas K c i hi
local notation "ηp" => nativeD5PublishedCompletedOriginalSectionUnit K c i hi T₀ T₁ T η₁ η₂
local notation "P" => nativeD5PublishedCompletedCechFaces K c i hi T point
local notation "σ" => nativeD5PublishedCompletedOriginalSurfaceGamma K c i hi
local notation "F" => nativeD5PublishedCompletedOriginalAllEndHZero K c i hi T₀ T₁ T η₁ η₂ aff₁ aff₂ point
local notation "G" => nativeD5PublishedCompletedOriginalTwoTensorEnd K c i hi T₀ T₁ T η₁ η₂ aff₁ aff₂
  point₀ point₁ point augmented

theorem nativeD5PublishedCompletedOriginalTwoTensorEnd_eq_allEndHZero (f : End T₀) :
    G f = F f := by
  apply (P).originalEntry_injective σ (nativeD5PublishedCompletedOriginalAllEndCover K c i hi)
    (nativeD5PublishedCompletedCechZeroOverlap K c i hi T point)
  funext s
  let W := nativeActualCechZeroOpen A₀ s
  let V := nativeD5PublishedCompletedToOriginalSix K c i hi ⁻¹ᵁ W
  let hs : s.val.Nonempty := Finset.card_pos.mp (s.property.symm ▸ Nat.succ_pos 0)
  let h := nativeD5PublishedCompletedOriginalSectionUnit_on_nonemptyFace K c i hi T₀ T₁ T η₁ η₂ aff₁ aff₂ s.val hs
  let hI := nativeD5PublishedCompletedOriginalFiniteFace_actualInverse K c i hi s.val
  have hlocal : evalLinear V T (G f) = (ηp).originalEndOnAffine W h (evalLinear W T₀ f) :=
    (ηp).originalEndOnAffine_unique W h (evalLinear W T₀ f) (evalLinear V T (G f))
      (fun x => nativeD5PublishedCompletedOriginalTwoTensorEnd_acts_on_singleton K c i hi T₀ T₁ T η₁ η₂
        aff₁ aff₂ point₀ point₁ point augmented f s x)
  have hmove {L : (publishedIndependentCompleted K c i hi).Opens} (same : V = L) :
      evalLinear L T (G f) = (ηp).originalGlobalEndRingOnOpen W h same f := by
    subst L
    exact hlocal
  change evalLinear (nativeActualCechZeroOpen A s) T (G f) = evalLinear (nativeActualCechZeroOpen A s) T (F f)
  exact (hmove hI).trans
    (nativeD5PublishedCompletedOriginalAllEndHZero_reads K c i hi T₀ T₁ T η₁ η₂ aff₁ aff₂ point f s).symm

#print axioms nativeD5PublishedCompletedOriginalTwoTensorEnd_eq_allEndHZero
end HigherReconstruction.D5ActualAffine
end
