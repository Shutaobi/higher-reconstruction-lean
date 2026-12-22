import D5ActualPublishedCompletedOriginalTwoTensorEndCompare
import D5ActualOriginalSixAugmentedFromEndSheafTopPositive
import D5ActualOriginalEndSheafTopPositiveFiniteGate

/-! The first five positive cohomology quotients of the original End
sheaf are the only positive input for this ordinary same-bundle
two-tensor comparison. The augmented row itself is constructed,
and neither the comparison with derived Γ nor vanishing is assumed
inside a new augmentation hypothesis. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry
open HigherReconstruction.D5Contact.Formal.Geometry.Affine
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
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
variable (point₀ : ∀ a, NativeActualTPointwiseSplit T₀ (nativeD5OriginalSixOrderedAtlas K a))
variable (point₁ : ∀ a, NativeActualTPointwiseSplit T₁ (nativeD5ArcSixOrderedAtlas K c a))
variable (point : ∀ a, NativeActualTPointwiseSplit T (nativeD5PublishedCompletedOrderedAtlas K c i hi a))
variable (positive5 : ∀ j : Fin 5, Subsingleton (nativeD5OriginalEndSheafTopPositiveCoh K T₀ (j : ℕ)))

local notation "aug₅" => nativeD5OriginalSixAugmented_fromEndSheafTopPositive K T₀ point₀
  (Iff.mpr (nativeD5OriginalEndSheafTopPositiveCoh_iff_first_five K T₀) positive5)
local notation "F" => nativeD5PublishedCompletedOriginalAllEndHZero K c i hi T₀ T₁ T η₁ η₂ aff₁ aff₂ point
local notation "G" => nativeD5PublishedCompletedOriginalTwoTensorEnd K c i hi T₀ T₁ T η₁ η₂ aff₁ aff₂
  point₀ point₁ point aug₅

theorem nativeD5PublishedCompletedOriginalTwoTensorEnd_eq_allEnd_from_positiveFive (f : End T₀) :
    G f = F f :=
  nativeD5PublishedCompletedOriginalTwoTensorEnd_eq_allEndHZero K c i hi T₀ T₁ T η₁ η₂
    aff₁ aff₂ point₀ point₁ point aug₅ f

theorem nativeD5PublishedCompletedOriginalNamedGlobalMark_eq_allEnd_from_positiveFive
    (j₀ : nativeStructureModule (literalSixChartScheme K) ⟶ T₀)
    (p₀ : T₀ ⟶ nativeStructureModule (literalSixChartScheme K)) :
    nativeD5PublishedCompletedOriginalNamedGlobalMark K c i hi T₀ T₁ T η₁ η₂ aff₁ aff₂
      point₀ point₁ point aug₅ j₀ p₀ = F (p₀ ≫ j₀) :=
  (nativeD5PublishedCompletedOriginalTwoTensorEnd_mark K c i hi T₀ T₁ T η₁ η₂ aff₁ aff₂
    point₀ point₁ point aug₅ j₀ p₀).symm.trans
      (nativeD5PublishedCompletedOriginalTwoTensorEnd_eq_allEnd_from_positiveFive K c i hi
        T₀ T₁ T η₁ η₂ aff₁ aff₂ point₀ point₁ point positive5 (p₀ ≫ j₀))

#print axioms nativeD5PublishedCompletedOriginalTwoTensorEnd_eq_allEnd_from_positiveFive
#print axioms nativeD5PublishedCompletedOriginalNamedGlobalMark_eq_allEnd_from_positiveFive
end HigherReconstruction.D5ActualAffine
end
