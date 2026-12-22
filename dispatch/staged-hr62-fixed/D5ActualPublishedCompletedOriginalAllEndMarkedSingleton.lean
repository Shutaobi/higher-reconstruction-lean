import D5ActualPublishedCompletedOriginalAllEndHZero
import D5ActualSameOriginalCechGlobalOldEnd
import D5ActualPublishedCompletedOriginalMarkedZeroCochain

/-! Compare the ordinary all-End map at the very same original
p₀ ≫ j₀ with the established actual published marked matrices. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Affine
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HROriginalSecondSixthGlue HROriginalKMSixArcGlued HROriginalKMSixArcToOld
open HROriginalKMSixCompletedToArc HROriginalPublishedIndependentCompleted
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)
variable (T₀ : (literalSixChartScheme K).Modules) (T₁ : (originalSixArcGlued K c).Modules)
variable (T : (publishedIndependentCompleted K c i hi).Modules)
variable (η₁ : NativeActualRelativeSectionUnit (originalSixArcToOld K c) T₀ T₁)
variable (η₂ : NativeActualRelativeSectionUnit (originalSixCompletedToArc K c i hi) T₁
  (nativeD5PublishedBundleAsNative K c i hi T))
variable (aff₁ : η₁.AffineLocalTensorInput) (aff₂ : η₂.AffineLocalTensorInput)
variable (point : ∀ a, NativeActualTPointwiseSplit T (nativeD5PublishedCompletedOrderedAtlas K c i hi a))
variable (j₀ : nativeStructureModule (literalSixChartScheme K) ⟶ T₀)
variable (p₀ : T₀ ⟶ nativeStructureModule (literalSixChartScheme K))
local notation "A" => nativeD5PublishedCompletedOrderedAtlas K c i hi
local notation "σ" => nativeD5PublishedCompletedOriginalSurfaceGamma K c i hi
local notation "ηp" => nativeD5PublishedCompletedOriginalSectionUnit K c i hi T₀ T₁ T η₁ η₂
local notation "F" => nativeD5PublishedCompletedOriginalAllEndHZero K c i hi T₀ T₁ T η₁ η₂ aff₁ aff₂ point

theorem nativeD5PublishedCompletedOriginalAllEndHZero_mark_singleton (s : Intersection 6 0) :
    nativeActualCechOriginalAugmentation T A σ (F (p₀ ≫ j₀)) s =
      nativeD5PublishedCompletedOriginalMarkedZeroCochain K c i hi T₀ T₁ T η₁ η₂ aff₁ aff₂ j₀ p₀ s := by
  let hs : s.val.Nonempty := Finset.card_pos.mp (s.property.symm ▸ Nat.succ_pos 0)
  let W := nativeAtlasFiniteIntersection (nativeD5OriginalSixOrderedAtlas K) s.val
  let V := nativeD5PublishedCompletedOriginalInverseFace K c i hi s.val
  let hA := nativeD5PublishedCompletedOriginalSectionUnit_on_nonemptyFace K c i hi T₀ T₁ T η₁ η₂ aff₁ aff₂ s.val hs
  let hI := nativeD5PublishedCompletedOriginalFiniteFace_actualInverse K c i hi s.val
  let D := nativeD5PublishedCompletedOriginalMarkedMatrixOnInverseFace K c i hi T₀ T₁ T η₁ η₂ aff₁ aff₂ j₀ p₀ s.val hs
  have htransport {L : (publishedIndependentCompleted K c i hi).Opens} (h : V = L) :
      actualPullbackOldAffineMarkOnOpen W j₀ p₀ ηp hA h =
        nativeActualEndOpenAlgebraCongr σ T h D := by
    subst L
    rfl
  calc
    _ = evalLinear (nativeActualCechZeroOpen A s) T (F (p₀ ≫ j₀)) :=
      nativeActualCechOriginalAugmentation_reads T A σ (F (p₀ ≫ j₀)) s
    _ = (ηp).originalGlobalEndRingOnOpen W hA hI (p₀ ≫ j₀) :=
      nativeD5PublishedCompletedOriginalAllEndHZero_reads K c i hi T₀ T₁ T η₁ η₂ aff₁ aff₂ point (p₀ ≫ j₀) s
    _ = actualPullbackOldAffineMarkOnOpen W j₀ p₀ ηp hA hI :=
      (ηp).originalGlobalEndRingOnOpen_mark W hA hI j₀ p₀
    _ = _ := htransport hI

#print axioms nativeD5PublishedCompletedOriginalAllEndHZero_mark_singleton
end HigherReconstruction.D5ActualAffine
end
